-- Luau | Tactics.luau | luan. Elaborate names and scripts to ordinary kernel terms.
local Kernel = require("./Kernel")
local K = Kernel
local T = {}
local var, pi, lam, app, const = K.var, K.pi, K.lam, K.app, K.const
local fixed =
	{ ["Nat.rec"] = true, ["Nat.add"] = true, ["Nat.mul"] = true, And = true, Or = true, Iff = true, Not = true }
function T.binder(name)
	if fixed[name] then
		error("reserved binder name: " .. name, 0)
	end
	return var(name)
end
local function resolve(s, ctx, name)
	if name ~= "_" then
		for i = #ctx, 1, -1 do
			if ctx[i][2] == name then
				return ctx[i]
			end
		end
		if s.env[name] then
			return const(name)
		end
	end
	error("unknown name: " .. name, 0)
end

local function elab(s, ctx, raw): any
	K.tick(s)
	local tag, a, b, c = raw[1], raw[2], raw[3], raw[4]
	if tag == "name" then
		return resolve(s, ctx, a)
	end
	if tag == "sort" then
		return K.sort(a)
	end
	if tag == "nat" then
		return K.nat(a)
	end
	if tag == "pi" or tag == "lam" then
		local domain = elab(s, ctx, b)
		K.level(s, ctx, domain)
		-- The parser shares a domain object only within one binder group.
		local function group(name, inner, body)
			local x = T.binder(name)
			local nextCtx = K.extend(inner, x, domain)
			if body[1] == tag and body[3] == b then
				return { tag, x, domain, group(body[2], nextCtx, body[4]) }
			end
			return { tag, x, domain, elab(s, nextCtx, body) }
		end
		return group(a, ctx, c)
	end
	if tag == "app" then
		-- The motive is explicit; the kernel checks its universe from the term.
		if a[1] == "app" and a[2][1] == "app" and a[2][2][1] == "app" then
			local head = a[2][2][2]
			if head[1] == "name" and head[2] == "Nat.rec" then
				return { "rec", elab(s, ctx, a[2][2][3]), elab(s, ctx, a[2][3]), elab(s, ctx, a[3]), elab(s, ctx, b) }
			end
		end
		return app(elab(s, ctx, a), elab(s, ctx, b))
	end
	if tag == "eq" then
		local lhs = elab(s, ctx, a)
		return { "eq", K.infer(s, ctx, lhs), lhs, elab(s, ctx, b) }
	end
	error("invalid expression", 0)
end
T.elab = elab

-- Preserve the head of Church encodings when choosing logical rules.
local function connective(t)
	if t[1] == "app" and t[2][1] == "app" and t[2][2][1] == "const" then
		return t[2][2][2], t[2][3], t[3]
	end
	if t[1] == "const" then
		return t[2]
	end
	return nil
end

local function reflexivity(s, goal)
	local ty = K.whnf(s, goal)
	if ty[1] == "eq" and K.equal(s, ty[3], ty[4]) then
		return { "refl", ty[3] }
	end
	return nil
end

local function assumption(s, ctx, goal)
	for i = #ctx, 1, -1 do
		if K.equal(s, ctx[ctx[i]], goal) then
			return ctx[i]
		end
	end
	return nil
end

-- First-order matching only. Inferred arguments are checked again after instantiation.
-- A match never becomes evidence; even a bad match must pass kernel checking.
local function match(s, t, g, slots, values)
	if slots[t] then
		if values[t] then
			return K.equal(s, values[t], g)
		end
		values[t] = g
		return true
	end
	if t[1] == "app" and g[1] == "app" then
		return match(s, t[2], g[2], slots, values) and match(s, t[3], g[3], slots, values)
	end
	if t[1] == "eq" and g[1] == "eq" then
		for i = 2, 4 do
			if not match(s, t[i], g[i], slots, values) then
				return false
			end
		end
		return true
	end
	return K.equal(s, t, g)
end

local function applyRule(s, ctx, goal, fn, solve)
	local original = K.infer(s, ctx, fn)
	local ty, slots, args = original, {}, {}
	while true do
		local values = {}
		if match(s, ty, goal, slots, values) then
			local result, cursor = fn, original
			for _, slot in ipairs(args) do
				cursor = K.whnf(s, cursor)
				local arg = values[slot] or solve(ctx, cursor[3])
				if not arg then
					return nil
				end
				K.check(s, ctx, arg, cursor[3])
				result, cursor = app(result, arg), K.open(s, cursor, arg)
			end
			K.check(s, ctx, result, goal)
			return result
		end
		if ty[1] ~= "pi" then
			ty = K.whnf(s, ty)
		end
		if ty[1] ~= "pi" then
			return nil
		end
		local x = var(ty[2][2])
		slots[x] = true
		table.insert(args, x)
		ty = K.open(s, ty, x)
	end
end

local function both(s, kind, a, b, ctx, solve)
	local l, r = a, b
	if kind == "Iff" then
		l, r = pi(var("_"), a, b), pi(var("_"), b, a)
	end
	local left = solve(ctx, l)
	if not left then
		return nil
	end
	local right = solve(ctx, r)
	if not right then
		return nil
	end
	return app(const(kind .. ".intro"), a, b, left, right)
end

-- Bounded constructive search. Failed branches don't consume the script cursor.
local function auto(s, ctx, goal, depth)
	if depth < 0 then
		return nil
	end
	local proof = assumption(s, ctx, goal) or reflexivity(s, goal)
	if proof then
		return proof
	end
	local kind, a, b = connective(goal)
	if kind == "True" then
		return const("True.intro")
	end
	local function search(c, g)
		return auto(s, c, g, depth - 1)
	end
	if kind == "And" or kind == "Iff" then
		proof = both(s, kind, a, b, ctx, search)
		if proof then
			return proof
		end
	elseif kind == "Or" then
		local l = search(ctx, a)
		if l then
			return app(const("Or.inl"), a, b, l)
		end
		local r = search(ctx, b)
		if r then
			return app(const("Or.inr"), a, b, r)
		end
	elseif goal[1] == "pi" or (goal[1] == "app" and connective(goal[2]) == "Not") then
		local ty = K.whnf(s, goal)
		local x = var("h" .. #ctx)
		local body = search(K.extend(ctx, x, ty[3]), K.open(s, ty, x))
		if body then
			return lam(x, ty[3], body)
		end
	end
	for i = #ctx, 1, -1 do
		local h = ctx[i]
		local head, p, q = connective(ctx[h])
		if head == "False" and K.level(s, ctx, goal) == 0 then
			return app(h, goal)
		end
		if head == "And" then
			if K.equal(s, p, goal) then
				return app(const("And.left"), p, q, h)
			end
			if K.equal(s, q, goal) then
				return app(const("And.right"), p, q, h)
			end
		elseif ctx[h][1] == "pi" then
			local ok, result = pcall(applyRule, s, ctx, goal, h, search)
			K.tick(s)
			if ok and result then
				return result
			end
		end
	end
	return nil
end

local function rewrite(s, ctx, goal, rules, i, solve)
	if i > #rules then
		return reflexivity(s, goal) or solve(ctx, goal)
	end
	local reverse, raw = rules[i][1], rules[i][2]
	local h = elab(s, ctx, raw)
	local eq = K.whnf(s, K.infer(s, ctx, h))
	if eq[1] ~= "eq" then
		error("rw requires a proof of equality", 0)
	end
	local from, to = eq[3], eq[4]
	if reverse then
		from, to = to, from
	end
	local x, changed = var("z"), false
	local function replace(t)
		if K.equal(s, t, from) then
			changed = true
			return x
		end
		return K.map(s, t, replace)
	end
	local body = replace(goal)
	if not changed then
		body = replace(K.normalize(s, goal))
	end
	if not changed then
		error("rw: pattern not found: " .. K.show(s, from), 0)
	end
	local motive = lam(x, eq[2], body)
	K.infer(s, ctx, motive)
	local proof = rewrite(s, ctx, K.subst(s, body, x, to), rules, i + 1, solve)
	return { "transport", h, motive, proof, not reverse }
end

function T.prove(s, ctx, goal, scriptSteps)
	local cursor = 0
	local function solve(c, g): any
		K.tick(s)
		cursor += 1
		local step = scriptSteps[cursor]
		if not step then
			error("unsolved goal: " .. K.show(s, g), 0)
		end
		local op, a = step[1], step[2]
		if s.trace then
			local locals = {}
			for _, x in ipairs(c) do
				table.insert(locals, x[2] .. " : " .. K.show(s, c[x]))
			end
			table.insert(s.trace, { tactic = op, goal = K.show(s, g), context = locals })
		end
		local function finish(term)
			if not term then
				error(op .. " failed on goal " .. K.show(s, g), 0)
			end
			K.check(s, c, term, g)
			return term
		end
		if op == "intro" then
			local function intro(i, context, target)
				if i > #step then
					return solve(context, target)
				end
				local ty = K.whnf(s, target)
				if ty[1] ~= "pi" then
					error("intro expected a function goal", 0)
				end
				local x = T.binder(step[i])
				return lam(x, ty[3], intro(i + 1, K.extend(context, x, ty[3]), K.open(s, ty, x)))
			end
			return intro(2, c, g)
		elseif op == "exact" then
			return finish(elab(s, c, a))
		elseif op == "assumption" then
			return finish(assumption(s, c, g))
		elseif op == "rfl" then
			return finish(reflexivity(s, g))
		elseif op == "auto" then
			return finish(auto(s, c, g, 8))
		elseif op == "trivial" then
			return finish(auto(s, c, g, 1))
		elseif op == "apply" then
			return finish(applyRule(s, c, g, elab(s, c, a), solve))
		elseif op == "rw" then
			return rewrite(s, c, g, step, 2, solve)
		elseif op == "have" then
			local x, ty, v = T.binder(a), elab(s, c, step[3]), elab(s, c, step[4])
			K.level(s, c, ty)
			K.check(s, c, v, ty)
			return app(lam(x, ty, solve(K.extend(c, x, ty), g)), v)
		elseif op == "symm" then
			local ty = K.whnf(s, g)
			if ty[1] ~= "eq" then
				error("symm requires equality", 0)
			end
			local x = var("z")
			local h = solve(c, { "eq", ty[2], ty[4], ty[3] })
			return { "transport", h, lam(x, ty[2], { "eq", ty[2], x, ty[4] }), { "refl", ty[4] }, false }
		elseif op == "induction" then
			local n = elab(s, c, a)
			if n[1] ~= "var" then
				error("induction expects a local Nat", 0)
			end
			K.check(s, c, n, K.Nat)
			local x = var("k")
			local family = lam(x, K.Nat, K.subst(s, g, n, x))
			local base = solve(c, K.subst(s, g, n, K.nat(0)))
			local ih = K.subst(s, g, n, x)
			local target = K.subst(s, g, n, app(K.succ, x))
			local nextStep = solve(c, pi(x, K.Nat, pi(var("_"), ih, target)))
			return { "rec", family, base, nextStep, n }
		elseif op == "cases" then
			local h = elab(s, c, a)
			local head, p, q = connective(K.infer(s, c, h))
			if K.level(s, c, g) ~= 0 then
				error("cases requires a proposition goal", 0)
			end
			if head == "And" then
				return app(h, g, solve(c, pi(var("_"), p, pi(var("_"), q, g))))
			end
			if head == "Or" then
				local l = solve(c, pi(var("_"), p, g))
				return app(h, g, l, solve(c, pi(var("_"), q, g)))
			end
			if head == "Exists" then
				local x = var("x")
				return app(h, g, solve(c, pi(x, p, pi(var("_"), app(q, x), g))))
			end
			if head == "False" then
				return app(h, g)
			end
			error("cases expected And, Or, Exists or False", 0)
		end
		local head, p, q = connective(g)
		if op == "constructor" and (head == "And" or head == "Iff") then
			return both(s, head, p, q, c, solve)
		end
		if op == "constructor" and head == "True" then
			return const("True.intro")
		end
		if head == "Or" and (op == "left" or op == "right") then
			local isLeft = op == "left"
			return app(const(if isLeft then "Or.inl" else "Or.inr"), p, q, solve(c, if isLeft then p else q))
		end
		if head == "Exists" and op == "exists" then
			local x = elab(s, c, a)
			K.check(s, c, x, p)
			local target = if q[1] == "lam" then K.open(s, q, x) else app(q, x)
			return app(const("Exists.intro"), p, q, x, solve(c, target))
		end
		error(op .. " failed on goal " .. K.show(s, g), 0)
	end
	local proof = solve(ctx, goal)
	if cursor ~= #scriptSteps then
		error("no goals left before " .. scriptSteps[cursor + 1][1], 0)
	end
	return proof
end
return table.freeze(T)
