-- Luau | Main.luau | luan public API. Each session owns its environment.
local Parser = require("./Parser")
local Kernel = require("./Kernel")
local Tactics = require("./Tactics")
local K = Kernel

-- Logical connectives are checked definitions, not additional inference rules.
local prelude = [[
def False : Prop := ∀ (P : Prop), P
def True : Prop := ∀ (P : Prop), P → P
def True.intro : True := fun (P : Prop) (p : P) => p
def False.elim (P : Prop) (h : False) : P := h P
def Not (P : Prop) : Prop := P → False
def And (P Q : Prop) : Prop := ∀ (R : Prop), (P → Q → R) → R
def And.intro (P Q : Prop) (p : P) (q : Q) : And P Q := fun (R : Prop) (f : P → Q → R) => f p q
def And.left (P Q : Prop) (h : And P Q) : P := h P (fun (p : P) (q : Q) => p)
def And.right (P Q : Prop) (h : And P Q) : Q := h Q (fun (p : P) (q : Q) => q)
def Or (P Q : Prop) : Prop := ∀ (R : Prop), (P → R) → (Q → R) → R
def Or.inl (P Q : Prop) (p : P) : Or P Q := fun (R : Prop) (f : P → R) (g : Q → R) => f p
def Or.inr (P Q : Prop) (q : Q) : Or P Q := fun (R : Prop) (f : P → R) (g : Q → R) => g q
def Iff (P Q : Prop) : Prop := And (P → Q) (Q → P)
def Iff.intro (P Q : Prop) (f : P → Q) (g : Q → P) : Iff P Q := And.intro (P → Q) (Q → P) f g
def Exists (A : Type) (P : A → Prop) : Prop := ∀ (R : Prop), (∀ (x : A), P x → R) → R
def Exists.intro (A : Type) (P : A → Prop) (x : A) (h : P x) : Exists A P := fun (R : Prop) (f : ∀ (y : A), P y → R) => f x h
def id (A : Type) (x : A) : A := x
def compose (A B C : Type) (f : B → C) (g : A → B) (x : A) : C := f (g x)
def Nat.zero : Nat := 0
theorem Eq.refl (A : Type) (x : A) : x = x := by rfl
theorem Eq.symm (A : Type) (x y : A) (h : x = y) : y = x := by rw [h]
theorem Eq.trans (A : Type) (x y z : A) (h : x = y) (k : y = z) : x = z := by rw [h, k]
theorem congrArg (A B : Type) (f : A → B) (x y : A) (h : x = y) : f x = f y := by rw [h]
theorem Nat.add_zero (n : Nat) : n + 0 = n := by rfl
theorem Nat.zero_add (n : Nat) : 0 + n = n := by
  induction n
  rfl
  intro k ih
  rw [ih]
theorem Nat.add_succ (a b : Nat) : a + Nat.succ b = Nat.succ (a + b) := by rfl
theorem Nat.succ_add (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b
  rfl
  intro k ih
  rw [ih]
theorem Nat.add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c
  rfl
  intro k ih
  rw [ih]
theorem Nat.add_comm (a b : Nat) : a + b = b + a := by
  induction b
  rw [Nat.zero_add a]
  intro k ih
  rw [Nat.succ_add k a, Nat.add_succ a k, ih]
theorem Nat.mul_zero (a : Nat) : a * 0 = 0 := by rfl
theorem Nat.zero_mul (a : Nat) : 0 * a = 0 := by
  induction a
  rfl
  intro k ih
  rw [ih]
theorem Nat.mul_one (a : Nat) : a * 1 = a := by rw [Nat.zero_add a]
]]

export type Result = { kind: string, name: string?, type: string, value: string? }
export type Step = { tactic: string, goal: string, context: { string } }
export type Session = {
	run: (Session, string) -> { Result },
	tryRun: (Session, string) -> (boolean, { Result } | string),
	infer: (Session, string) -> string,
	eval: (Session, string) -> string,
	check: (Session, string, string) -> boolean,
	defEq: (Session, string, string) -> boolean,
	inspect: (Session, string) -> Result,
	fork: (Session) -> Session,
	names: (Session) -> { string },
	trace: (Session, string) -> (boolean, { Step }, string?),
	evalNat: (Session, string, ...number) -> number,
}
local function source(text)
	assert(type(text) == "string", "expected source string")
	assert(#text <= 65536, "source exceeds 65536 bytes")
	return text
end

local function expression(s, text)
	local t = Tactics.elab(s, {}, Parser.expr(source(text)))
	local ty = K.infer(s, {}, t)
	return t, ty
end

local function inspect(s, name)
	local entry = s.env[name]
	if not entry then
		error("unknown declaration: " .. tostring(name), 0)
	end
	return {
		kind = entry.kind or "primitive",
		name = name,
		type = K.show(s, entry.type),
		value = if entry.body then K.show(s, entry.body) else nil,
	}
end

local function execute(s, cmd)
	local kind, name = cmd.kind, cmd.name
	if kind == "#print" then
		return inspect(s, name)
	end
	if kind == "#check" or kind == "#reduce" or kind == "#eval" then
		local t = Tactics.elab(s, {}, cmd.value)
		local ty = K.infer(s, {}, t)
		return { kind = kind, type = K.show(s, ty), value = if kind == "#check"
			then nil
			else K.show(s, K.normalize(s, t)) }
	end
	if name and (s.env[name] or name == "Nat.rec" or name == "_") then
		error("duplicate or reserved name: " .. name, 0)
	end
	local ctx, domains = {}, {}
	for _, binder in ipairs(cmd.binders) do
		local ty = domains[binder[2]] or Tactics.elab(s, ctx, binder[2])
		domains[binder[2]] = ty
		K.level(s, ctx, ty)
		ctx = K.extend(ctx, Tactics.binder(binder[1]), ty)
	end
	local ty = Tactics.elab(s, ctx, cmd.type)
	local u = K.level(s, ctx, ty)
	if kind == "theorem" and u ~= 0 then
		error("theorem result must be a proposition", 0)
	end
	local body = if cmd.tactics then Tactics.prove(s, ctx, ty, cmd.tactics) else Tactics.elab(s, ctx, cmd.value)
	for i = #ctx, 1, -1 do
		local x = ctx[i]
		body, ty = K.lam(x, ctx[x], body), K.pi(x, ctx[x], ty)
	end
	-- Recheck the closed result, including every term synthesized by tactics.
	K.level(s, {}, ty)
	K.check(s, {}, body, ty)
	if name then
		s.env[name] = { kind = kind, type = ty, body = body, opaque = kind == "theorem" }
	end
	return { kind = kind, name = name, type = K.show(s, ty) }
end

local function batch(s, text)
	local out = {}
	for _, cmd in ipairs(Parser.commands(source(text))) do
		local ok, result = pcall(execute, s, cmd)
		if not ok then
			error(("line %d (%s): %s"):format(cmd.line, cmd.name or cmd.kind, tostring(result)), 0)
		end
		table.insert(out, result)
	end
	return out
end

local base = { env = K.primitives(), left = 1000000 }
batch(base, prelude)
local function session(env, limit): Session
	local api = {}
	local function state()
		return { env = env, left = limit }
	end
	function api:run(text)
		local staged = { env = table.clone(env), left = limit }
		local out = batch(staged, text)
		env = staged.env
		return out
	end
	function api:tryRun(text)
		return pcall(api.run, api, text)
	end
	function api:trace(text)
		local steps = {}
		local ok, err = pcall(batch, { env = table.clone(env), left = limit, trace = steps }, text)
		return ok, steps, if ok then nil else tostring(err)
	end
	function api:infer(text)
		local s = state()
		local _, ty = expression(s, text)
		return K.show(s, ty)
	end
	function api:eval(text)
		local s = state()
		local t = expression(s, text)
		return K.show(s, K.normalize(s, t))
	end
	function api:evalNat(text, ...: number): number
		local s = state()
		local t = Tactics.elab(s, {}, Parser.expr(source(text)))
		for i = 1, select("#", ...) do
			local n = select(i, ...)
			assert(type(n) == "number", "expected Nat argument")
			t = K.app(t, K.nat(n))
		end
		K.check(s, {}, t, K.Nat)
		local value = K.whnf(s, t)
		assert(value[1] == "nat", "Nat did not reduce to a literal")
		return value[2]
	end
	function api:check(text, expected)
		local s = state()
		local ty = Tactics.elab(s, {}, Parser.expr(source(expected)))
		K.level(s, {}, ty)
		K.check(s, {}, Tactics.elab(s, {}, Parser.expr(source(text))), ty)
		return true
	end
	function api:defEq(lhs, rhs)
		local s = state()
		local l, a = expression(s, lhs)
		local r, b = expression(s, rhs)
		return K.equal(s, a, b) and K.equal(s, l, r)
	end
	function api:fork()
		return session(env, limit)
	end
	function api:inspect(name)
		return inspect(state(), name)
	end
	function api:names()
		local out = {}
		for name in pairs(env) do
			table.insert(out, name)
		end
		table.sort(out)
		return out
	end
	return table.freeze(api)
end

local function new(options: { fuel: number }?): Session
	local limit = if options then options.fuel else 250000
	assert(
		type(limit) == "number" and limit % 1 == 0 and limit > 0 and limit <= 10000000,
		"fuel must be an integer from 1 to 10000000"
	)
	return session(base.env, limit)
end
return table.freeze({ new = new, version = "0.1.0" })
