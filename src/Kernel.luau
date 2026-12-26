-- Luau | Kernel.luau | luan. No parser, tactics, environment mutation or host callbacks here.
-- Variables are object identities, not names. A type stored in a term is never evidence
-- of its own validity: infer checks it against the local context on every binder.
local K = {}
local function var(name)
	return { "var", name }
end
local function sort(n)
	return { "sort", n }
end
local function const(name)
	return { "const", name }
end
local function pi(x, a, b)
	return { "pi", x, a, b }
end
local function lam(x, a, b)
	return { "lam", x, a, b }
end
local function app(f, ...)
	for i = 1, select("#", ...) do
		f = { "app", f, (select(i, ...)) }
	end
	return f
end
local function nat(n)
	if n < 0 or n > 9007199254740991 or n % 1 ~= 0 then
		error("natural outside exact integer range", 0)
	end
	return { "nat", n }
end
local Nat = table.freeze(const("Nat"))
local succ = table.freeze(const("Nat.succ"))
K.var, K.pi, K.lam, K.app, K.const, K.sort, K.nat = var, pi, lam, app, const, sort, nat
K.Nat, K.succ = Nat, succ

function K.tick(s)
	s.left -= 1
	if s.left < 0 then
		error("work limit exceeded", 0)
	end
end

-- Child ranges exclude binder identities, flags and scalar payloads.
local last = { app = 3, pi = 4, lam = 4, eq = 4, refl = 2, transport = 4, rec = 5 }
function K.map(s, t, f)
	K.tick(s)
	local tag = t[1]
	local out = t
	for i = if tag == "pi" or tag == "lam" then 3 else 2, last[tag] or 1 do
		local item = f(t[i])
		if item ~= t[i] then
			if out == t then
				out = table.clone(t)
			end
			out[i] = item
		end
	end
	return out
end
local function subst(s, t, x, value)
	-- Unfolding a definition twice can put the same binder identity on both
	-- sides of a substitution. Rename before descending, even for a shared DAG.
	local seen = {}
	local function visit(node)
		if not seen[node] then
			seen[node] = true
			K.map(s, node, visit)
		end
		return node
	end
	local function walk(node)
		if node == x then
			return value
		end
		if node[1] == "lam" or node[1] == "pi" then
			if node[2] == x then
				return { node[1], node[2], walk(node[3]), node[4] }
			end
			if not seen[value] then
				visit(value)
			end
			if seen[node[2]] then
				local fresh = var(node[2][2])
				return { node[1], fresh, walk(node[3]), walk(subst(s, node[4], node[2], fresh)) }
			end
		end
		return K.map(s, node, walk)
	end
	return walk(t)
end
K.subst = subst
function K.open(s, t, value)
	return subst(s, t[4], t[2], value)
end

function K.extend(ctx, x, ty)
	local out = table.clone(ctx)
	out[x] = ty
	table.insert(out, x)
	return out
end

local function show(s, t: any, names, used, prec): string
	K.tick(s)
	local tag, a, b, c = t[1], t[2], t[3], t[4]
	local function pp(v, p)
		return show(s, v, names, used, p or 0)
	end
	local function wrap(level, str)
		return if prec > level then "(" .. str .. ")" else str
	end
	if tag == "var" then
		return names[t] or a
	end
	if tag == "nat" then
		return string.format("%.0f", a)
	end
	if tag == "const" then
		return a
	end
	if tag == "sort" then
		return if a == 0 then "Prop" elseif a == 1 then "Type" else "Type " .. (a - 1)
	end
	if tag == "app" then
		return wrap(8, pp(a, 8) .. " " .. pp(b, 9))
	end
	if tag == "eq" then
		return wrap(4, pp(b, 5) .. " = " .. pp(c, 5))
	end
	if tag == "refl" then
		return wrap(8, "rfl[" .. pp(a) .. "]")
	end
	if tag == "transport" then
		return wrap(
			8,
			(if t[5] then "transportRev " else "transport ") .. pp(a, 9) .. " " .. pp(b, 9) .. " " .. pp(c, 9)
		)
	end
	if tag == "rec" then
		return wrap(8, "Nat.rec[" .. pp(a) .. "] " .. pp(b, 9) .. " " .. pp(c, 9) .. " " .. pp(t[5], 9))
	end
	local name = a[2]
	if name == "_" and tag == "pi" then
		return wrap(1, pp(b, 2) .. " → " .. pp(c, 1))
	end
	if name == "_" then
		name = "x"
	end
	while used[name] or s.env[name] do
		name ..= "'"
	end
	local domain = pp(b)
	local previous = names[a]
	names[a], used[name] = name, true
	local body = pp(c)
	names[a], used[name] = previous, nil
	local binder = "(" .. name .. " : " .. domain .. ")"
	return wrap(0, if tag == "pi" then "∀ " .. binder .. ", " .. body else "fun " .. binder .. " => " .. body)
end
function K.show(s, t)
	return show(s, t, {}, {}, 0)
end

local function predecessor(n)
	if n[1] == "nat" and n[2] > 0 then
		return nat(n[2] - 1)
	end
	if n[1] == "app" and n[2][1] == "const" and n[2][2] == "Nat.succ" then
		return n[3]
	end
	return nil
end
local function whnf(s, t: any): any
	while true do
		K.tick(s)
		local tag, a, b = t[1], t[2], t[3]
		if tag == "const" then
			local entry = s.env[a]
			if not entry or not entry.body or entry.opaque then
				return t
			end
			t = entry.body
		elseif tag == "app" then
			local f = whnf(s, a)
			if f[1] == "lam" then
				t = K.open(s, f, b)
			elseif f[1] == "const" and f[2] == "Nat.succ" then
				local n = whnf(s, b)
				if n[1] == "nat" then
					return nat(n[2] + 1)
				end
				return app(succ, n)
			elseif f[1] == "app" and f[2][1] == "const" and (f[2][2] == "Nat.add" or f[2][2] == "Nat.mul") then
				local add = f[2][2] == "Nat.add"
				local n = whnf(s, b)
				local m = whnf(s, f[3])
				if n[1] == "nat" and m[1] == "nat" then
					return nat(if add then m[2] + n[2] else m[2] * n[2])
				end
				if n[1] == "nat" and n[2] == 0 then
					return if add then m else nat(0)
				end
				local pred = predecessor(n)
				if not pred then
					return app(f[2], m, n)
				end
				local prior = app(f[2], m, pred)
				t = if add then app(succ, prior) else app(const("Nat.add"), prior, m)
			else
				return if a == f then t else app(f, b)
			end
		elseif tag == "rec" then
			local n = whnf(s, t[5])
			if n[1] == "nat" and n[2] == 0 then
				t = b
			else
				local pred = predecessor(n)
				if not pred then
					return t
				end
				t = app(t[4], pred, { "rec", a, b, t[4], pred })
			end
		elseif tag == "transport" and whnf(s, a)[1] == "refl" then
			t = t[4]
		else
			return t
		end
	end
end
K.whnf = whnf
function K.normalize(s, t)
	return K.map(s, whnf(s, t), function(v)
		return K.normalize(s, v)
	end)
end

local function equal(s, l, r)
	K.tick(s)
	if l == r then
		return true
	end
	l, r = whnf(s, l), whnf(s, r)
	if l == r then
		return true
	end
	if l[1] ~= r[1] then
		return false
	end
	local tag = l[1]
	if tag == "var" then
		return false
	end
	if tag == "lam" or tag == "pi" then
		local fresh = var("x")
		return equal(s, l[3], r[3]) and equal(s, K.open(s, l, fresh), K.open(s, r, fresh))
	end
	if not last[tag] then
		return l[2] == r[2]
	end
	if tag == "transport" and l[5] ~= r[5] then
		return false
	end
	for i = 2, last[tag] do
		if not equal(s, l[i], r[i]) then
			return false
		end
	end
	return true
end
K.equal = equal

local infer: (any, any, any) -> any
local function check(s, ctx, t, expected)
	local actual = infer(s, ctx, t)
	if not equal(s, actual, expected) then
		error(
			"type mismatch: expected "
				.. K.show(s, expected)
				.. ", got "
				.. K.show(s, actual)
				.. " for "
				.. K.show(s, t),
			0
		)
	end
end
local function level(s, ctx, t): number
	local ty = whnf(s, infer(s, ctx, t))
	if ty[1] ~= "sort" then
		error("expected a type, got " .. K.show(s, t) .. " : " .. K.show(s, ty), 0)
	end
	return ty[2]
end
K.check, K.level = check, level

-- A motive must be a family of types, not just a function returning terms.
local function family(s, ctx, p, domain)
	local ty = whnf(s, infer(s, ctx, p))
	if ty[1] ~= "pi" or not equal(s, ty[3], domain) or whnf(s, ty[4])[1] ~= "sort" then
		error("invalid motive: " .. K.show(s, ty), 0)
	end
end
infer = function(s, ctx, t: any): any
	K.tick(s)
	local tag, a, b, c = t[1], t[2], t[3], t[4]
	if tag == "var" then
		return assert(ctx[t], "escaped variable: " .. a)
	end
	if tag == "const" then
		return assert(s.env[a], "unknown constant: " .. a).type
	end
	if tag == "nat" then
		return Nat
	end
	if tag == "sort" then
		if a < 0 or a % 1 ~= 0 or a > 65535 then
			error("invalid universe level", 0)
		end
		return sort(a + 1)
	end
	if tag == "pi" or tag == "lam" then
		local u = level(s, ctx, b)
		local inner = K.extend(ctx, a, b)
		if tag == "lam" then
			return pi(a, b, infer(s, inner, c))
		end
		local v = level(s, inner, c)
		return sort(if v == 0 then 0 else math.max(u, v))
	end
	if tag == "app" then
		local ty = whnf(s, infer(s, ctx, a))
		if ty[1] ~= "pi" then
			error("expected function, got " .. K.show(s, ty), 0)
		end
		check(s, ctx, b, ty[3])
		return K.open(s, ty, b)
	end
	if tag == "eq" then
		level(s, ctx, a)
		check(s, ctx, b, a)
		check(s, ctx, c, a)
		return sort(0)
	end
	if tag == "refl" then
		return { "eq", infer(s, ctx, a), a, a }
	end
	if tag == "transport" then
		local h = whnf(s, infer(s, ctx, a))
		if h[1] ~= "eq" then
			error("transport requires equality", 0)
		end
		family(s, ctx, b, h[2])
		check(s, ctx, c, app(b, if t[5] then h[4] else h[3]))
		return app(b, if t[5] then h[3] else h[4])
	end
	if tag == "rec" then
		family(s, ctx, a, Nat)
		check(s, ctx, b, app(a, nat(0)))
		local n = var("n")
		check(s, ctx, c, pi(n, Nat, pi(var("_"), app(a, n), app(a, app(succ, n)))))
		check(s, ctx, t[5], Nat)
		return app(a, t[5])
	end
	error("unrecognized kernel term", 0)
end
K.infer = infer

function K.primitives()
	local binary = pi(var("_"), Nat, pi(var("_"), Nat, Nat))
	return {
		Nat = { type = sort(1) },
		["Nat.succ"] = { type = pi(var("_"), Nat, Nat) },
		["Nat.add"] = { type = binary },
		["Nat.mul"] = { type = binary },
	}
end
return table.freeze(K)
