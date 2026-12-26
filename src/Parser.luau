--!strict
-- Pure Luau parser. Raw terms retain names; resolving binders belongs to elaboration.
local Parser = {}

export type Raw = { any }
export type Command = {
	kind: string,
	name: string?,
	binders: { Raw },
	type: Raw?,
	value: Raw?,
	tactics: { Raw }?,
	line: number,
}
type Token = { kind: string, text: string, line: number, column: number }

local commands: { [string]: boolean } = {
	def = true,
	theorem = true,
	example = true,
	["#check"] = true,
	["#reduce"] = true,
	["#eval"] = true,
	["#print"] = true,
}
local keywords: { [string]: boolean } = {
	Prop = true,
	Type = true,
	Sort = true,
	forall = true,
	fun = true,
	let = true,
	by = true,
}
local symbols: { [string]: string } = {
	["("] = "(",
	[")"] = ")",
	["["] = "[",
	["]"] = "]",
	[","] = ",",
	[";"] = ";",
	[":"] = ":",
	[":="] = ":=",
	["=>"] = "=>",
	["⇒"] = "=>",
	["∀"] = "forall",
	["λ"] = "fun",
	["+"] = "+",
	["*"] = "*",
	["="] = "=",
	["←"] = "←",
	["<-"] = "←",
	["→"] = "→",
	["->"] = "→",
	["↔"] = "↔",
	["<->"] = "↔",
	["∧"] = "∧",
	["/\\"] = "∧",
	["&&"] = "∧",
	["∨"] = "∨",
	["\\/"] = "∨",
	["||"] = "∨",
	["¬"] = "¬",
	["~"] = "¬",
	["!"] = "¬",
}

local function fail(line: number, column: number, message: string): never
	error(string.format("%d:%d: %s", line, column, message), 0)
end

local function wordKind(text: string, line: number, column: number): string
	if commands[text] then
		return "command"
	end
	if text:sub(1, 1) == "#" then
		return fail(line, column, "unknown command " .. text)
	end
	return if keywords[text] then "symbol" else "name"
end

local function nameStart(ch: string): boolean
	if #ch <= 1 then
		return ch:match("^[%a_]$") ~= nil
	end
	if symbols[ch] then
		return false
	end
	local cp = utf8.codepoint(ch)
	return (cp >= 0xC0 and cp <= 0x2AF and cp ~= 0xD7 and cp ~= 0xF7)
		or (cp >= 0x370 and cp <= 0x52F)
		or (cp >= 0x1E00 and cp <= 0x1FFF)
		or (cp >= 0x2100 and cp <= 0x214F)
		or (cp >= 0x4E00 and cp <= 0x9FFF)
		or (cp >= 0x1D400 and cp <= 0x1D7FF)
end

local function namePart(ch: string): boolean
	if nameStart(ch) or ch:match("^[%d'?!]$") then
		return true
	end
	if #ch <= 1 then
		return false
	end
	local cp = utf8.codepoint(ch)
	return (cp >= 0x300 and cp <= 0x36F) or (cp >= 0x2080 and cp <= 0x209C) or ch == "′"
end

local function lex(source: string): { Token }
	source = source:gsub("\r\n?", "\n")
	local tokens: { Token } = {}
	local i, line, column = 1, 1, 1
	local pattern = "^" .. utf8.charpattern
	local function character(): string
		if i > #source then
			return ""
		end
		local ch = source:match(pattern, i)
		if not ch or utf8.len(ch) ~= 1 then
			fail(line, column, "invalid UTF-8")
		end
		return ch
	end
	local ch = character()
	local function step()
		i += #ch
		if ch == "\n" then
			line, column = line + 1, 1
		else
			column += 1
		end
		ch = character()
	end
	local function emit(kind: string, text: string, row: number, col: number)
		table.insert(tokens, { kind = kind, text = text, line = row, column = col })
	end
	local function segment()
		if not nameStart(ch) then
			fail(line, column, "expected name")
		end
		local start = i
		repeat
			step()
		until not namePart(ch)
		local word = source:sub(start, i - 1)
		if word == "sorry" or word == "admit" then
			fail(line, column - #word, word .. " is not allowed")
		end
	end
	while i <= #source do
		local start, row, col = i, line, column
		local pair = source:sub(i, i + 1)
		if ch:match("%s") then
			step()
		elseif pair == "--" then
			repeat
				step()
			until ch == "" or ch == "\n"
		elseif pair == "/-" then
			local depth = 1
			step()
			step()
			while depth > 0 do
				local marker = source:sub(i, i + 1)
				if ch == "" then
					fail(row, col, "unterminated block comment")
				end
				if marker == "/-" or marker == "-/" then
					depth += if marker == "/-" then 1 else -1
					step()
				end
				step()
			end
		elseif ch == "#" or nameStart(ch) then
			if ch == "#" then
				step()
			end
			segment()
			while ch == "." do
				step()
				segment()
			end
			local text = source:sub(start, i - 1)
			emit(wordKind(text, row, col), text, row, col)
		elseif ch:match("%d") then
			repeat
				step()
			until not ch:match("%d")
			emit("nat", source:sub(start, i - 1), row, col)
		else
			-- Match longer ASCII spellings before their single-character prefixes.
			if source:sub(i, i + 2) == "<->" then
				emit("symbol", "↔", row, col)
				step()
				step()
			elseif #ch == 1 and #pair == 2 and symbols[pair] then
				emit("symbol", symbols[pair], row, col)
				step()
			else
				local symbol = symbols[ch]
				if not symbol then
					return fail(row, col, "unexpected character '" .. ch .. "'")
				end
				emit("symbol", symbol, row, col)
			end
			step()
		end
	end
	emit("eof", "<eof>", line, column)
	return tokens
end

-- Left and right binding powers. Application binds at 90; negation includes equality.
local infix: { [string]: { number } } = {
	["↔"] = { 10, 10 },
	["→"] = { 20, 20 },
	["∨"] = { 30, 30 },
	["∧"] = { 40, 40 },
	["="] = { 60, 61 },
	["+"] = { 70, 71 },
	["*"] = { 80, 81 },
}
local notation: { [string]: string } = {
	["↔"] = "Iff",
	["∨"] = "Or",
	["∧"] = "And",
	["+"] = "Nat.add",
	["*"] = "Nat.mul",
}
local noArgs: { [string]: boolean } = {
	assumption = true,
	constructor = true,
	left = true,
	right = true,
	rfl = true,
	symm = true,
	auto = true,
	trivial = true,
}
local oneTerm: { [string]: boolean } = {
	exact = true,
	apply = true,
	induction = true,
	cases = true,
	exists = true,
}

local function reader(source: string)
	local tokens = lex(source)
	local index = 1
	local token = tokens[index]
	-- Zero allows unrestricted continuation; tactics stop at every ungrouped newline.
	local indent = 0
	local function boundary(): boolean
		return index > 1 and token.column <= indent and token.line > tokens[index - 1].line
	end
	local function problem(message: string): never
		return fail(token.line, token.column, message .. ", found '" .. token.text .. "'")
	end
	local function take(): string
		if token.kind == "eof" then
			problem("unexpected end of input")
		end
		if indent == math.huge and boundary() then
			problem("unexpected newline in tactic")
		end
		local text = token.text
		index += 1
		token = tokens[index]
		return text
	end
	local function expect(text: string)
		if token.text ~= text then
			problem("expected '" .. text .. "'")
		end
		take()
	end
	local function name(): string
		if token.kind ~= "name" then
			problem("expected name")
		end
		return take()
	end
	local function numeral(offset: number): number
		if token.kind ~= "nat" then
			problem("expected natural number")
		end
		local n = tonumber(token.text)
		if not n or n > 9007199254740991 - offset then
			return problem("natural number out of exact range")
		end
		take()
		return n + offset
	end

	local expression: (number) -> Raw
	local function binders(allowBare: boolean): { Raw }
		local result: { Raw } = {}
		while token.text == "(" or (allowBare and #result == 0 and token.kind == "name") do
			local grouped = token.text == "("
			local outer = indent
			if grouped then
				take()
				indent = 0
			end
			local names = { name() }
			while token.kind == "name" do
				table.insert(names, name())
			end
			expect(":")
			local domain = expression(0)
			if grouped then
				expect(")")
				indent = outer
			end
			for _, id in names do
				table.insert(result, { id, domain })
			end
			if not grouped then
				break
			end
		end
		return result
	end
	local function atom(): Raw
		local text = token.text
		if token.kind == "name" then
			return { "name", take() }
		end
		if token.kind == "nat" then
			return { "nat", numeral(0) }
		end
		if text == "(" then
			take()
			local outer = indent
			indent = 0
			local term = expression(0)
			expect(")")
			indent = outer
			return term
		elseif text == "Prop" then
			take()
			return { "sort", 0 }
		elseif text == "Type" or text == "Sort" then
			take()
			if text == "Type" and (tokens[index].kind ~= "nat" or boundary()) then
				return { "sort", 1 }
			end
			return { "sort", numeral(if text == "Type" then 1 else 0) }
		elseif text == "¬" then
			take()
			return { "app", { "name", "Not" }, expression(50) }
		elseif text == "forall" or text == "fun" then
			take()
			local params = binders(true)
			if #params == 0 then
				problem("expected typed binder")
			end
			expect(if text == "forall" then "," else "=>")
			local body = expression(0)
			for j = #params, 1, -1 do
				body = { if text == "forall" then "pi" else "lam", params[j][1], params[j][2], body }
			end
			return body
		elseif text == "let" then
			take()
			local id = name()
			expect(":")
			local domain = expression(0)
			expect(":=")
			local value = expression(0)
			expect(";")
			return { "app", { "lam", id, domain, expression(0) }, value }
		end
		return problem("expected expression")
	end
	local function startsAtom(): boolean
		local text = token.text
		return token.kind == "name"
			or token.kind == "nat"
			or text == "("
			or text == "Type"
			or text == "Sort"
			or text == "Prop"
			or text == "¬"
			or text == "let"
			or text == "fun"
			or text == "forall"
	end
	expression = function(minPower: number): Raw
		local lhs = atom()
		while not boundary() do
			local power = infix[token.text]
			if power and power[1] >= minPower then
				local op = take()
				local rhs = expression(power[2])
				if op == "=" then
					if token.text == "=" then
						problem("parenthesize chained equality")
					end
					lhs = { "eq", lhs, rhs }
				elseif op == "→" then
					lhs = { "pi", "_", lhs, rhs }
				else
					lhs = { "app", { "app", { "name", notation[op] }, lhs }, rhs }
				end
			elseif minPower <= 90 and startsAtom() then
				lhs = { "app", lhs, atom() }
			else
				break
			end
		end
		return lhs
	end

	local function tactic(): Raw
		local op = token.text
		if not (noArgs[op] or oneTerm[op] or op == "intro" or op == "have" or op == "rw") then
			problem("expected tactic")
		end
		take()
		indent = math.huge
		local result: Raw = { op }
		if op == "intro" then
			repeat
				table.insert(result, name())
			until boundary() or token.kind ~= "name"
		elseif oneTerm[op] then
			result[2] = expression(0)
		elseif op == "have" then
			result[2] = name()
			expect(":")
			result[3] = expression(0)
			expect(":=")
			result[4] = expression(0)
		elseif op == "rw" then
			expect("[")
			indent = 0
			while true do
				local reverse = token.text == "←"
				if reverse then
					take()
				end
				table.insert(result, { reverse, expression(0) })
				if token.text ~= "," then
					break
				end
				take()
			end
			expect("]")
		end
		indent = 0
		return result
	end
	local function tactics(): { Raw }
		expect("by")
		local result: { Raw } = {}
		while true do
			table.insert(result, tactic())
			if token.text == ";" then
				take()
			elseif token.kind == "eof" or token.kind == "command" then
				break
			elseif token.line == tokens[index - 1].line then
				problem("expected newline or ';' after tactic")
			end
		end
		return result
	end
	local function command(): Command
		if token.kind ~= "command" then
			problem("expected command")
		end
		local kind = token.text
		local result: Command = { kind = kind, binders = {}, line = token.line }
		indent = token.column
		take()
		if kind == "#print" then
			result.name = name()
		elseif kind:sub(1, 1) == "#" then
			result.value = expression(0)
		else
			if kind ~= "example" then
				result.name = name()
			end
			result.binders = binders(false)
			expect(":")
			result.type = expression(0)
			expect(":=")
			if token.text == "by" then
				result.tactics = tactics()
			else
				result.value = expression(0)
			end
		end
		return result
	end
	local function parseTerm(): Raw
		local result = expression(0)
		if token.kind ~= "eof" then
			problem("expected end of input")
		end
		return result
	end
	local function parseCommands(): { Command }
		local result: { Command } = {}
		while token.kind ~= "eof" do
			table.insert(result, command())
		end
		return result
	end
	return { term = parseTerm, commands = parseCommands }
end

function Parser.expr(source: string): Raw
	return reader(source).term()
end

function Parser.commands(source: string): { Command }
	return reader(source).commands()
end

return table.freeze(Parser)
