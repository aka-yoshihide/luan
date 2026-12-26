--!strict
-- Run from the project root with .tools/luau.exe tests/parser.luau.
local Parser = require("../src/Parser")
local count = 0

local function same(actual: any, expected: any, path: string)
	if actual == expected then
		return
	end
	if type(actual) ~= "table" or type(expected) ~= "table" then
		error(`{path}: expected {expected}, got {actual}`)
	end
	for key, value in expected do
		same(actual[key], value, `{path}[{key}]`)
	end
	for key in actual do
		assert(expected[key] ~= nil, `{path}: unexpected field {key}`)
	end
end

local function check(source: string, expected: any, commands: boolean?)
	local actual = if commands then Parser.commands(source) else Parser.expr(source)
	same(actual, expected, source)
	count += 1
end

local function rejects(source: string, location: string, commands: boolean?)
	local parse: (string) -> any = if commands then Parser.commands else Parser.expr
	local ok, message = pcall(parse, source)
	assert(not ok, `accepted invalid input: {source}`)
	assert(tostring(message):sub(1, #location + 1) == location .. ":", `{source}: expected {location}, got {message}`)
	count += 1
end

local function id(name: string): Parser.Raw
	return { "name", name }
end
local function app(f: Parser.Raw, x: Parser.Raw): Parser.Raw
	return { "app", f, x }
end
local function op(name: string, a: Parser.Raw, b: Parser.Raw): Parser.Raw
	return app(app(id(name), a), b)
end
local function arrow(a: Parser.Raw, b: Parser.Raw): Parser.Raw
	return { "pi", "_", a, b }
end
local A, B, C, D, E = id("A"), id("B"), id("C"), id("D"), id("E")
local x, y, f, h, nat = id("x"), id("y"), id("f"), id("h"), id("Nat")
local prop: Parser.Raw = { "sort", 0 }
local one: Parser.Raw = { "nat", 1 }

check("Prop", prop)
check("Type", { "sort", 1 })
check("Type 3", { "sort", 4 })
check("Sort 0", prop)
check("Sort 8", { "sort", 8 })
check("0042", { "nat", 42 })
check("Foo.αβ.lemma' x₁", app(id("Foo.αβ.lemma'"), id("x₁")))
check("f/- one /- -- two -/\n end -/x -- sorry\n y", app(app(f, x), y))
check("f (x y) 1", app(app(f, app(x, y)), one))
check("x+y+1", op("Nat.add", op("Nat.add", x, y), one))
check("x*y*1", op("Nat.mul", op("Nat.mul", x, y), one))
check("A→B→C", arrow(A, arrow(B, C)))
check("A ∧ B ∧ C", op("And", A, op("And", B, C)))
check("A ∨ B ∨ C", op("Or", A, op("Or", B, C)))
local sum = op("Nat.add", one, op("Nat.mul", app(f, x), y))
local neg = app(id("Not"), { "eq", sum, A })
local expected = op("Iff", arrow(op("Or", op("And", neg, B), C), D), E)
check("¬1+f x*y=A∧B∨C→D↔E", expected)
check([[~1+f x*y=A /\ B \/ C -> D <-> E]], expected)
check("!(A && B) || C", op("Or", app(id("Not"), op("And", A, B)), C))
check("∀ (x y : A) (z : B x), x = y", { "pi", "x", A, { "pi", "y", A, { "pi", "z", app(B, x), { "eq", x, y } } } })
check("forall x y : A, B -> C", { "pi", "x", A, { "pi", "y", A, arrow(B, C) } })
check("fun (x y : A) => f x y", { "lam", "x", A, { "lam", "y", A, app(app(f, x), y) } })
check("(λ (x : A) ⇒ x) y", app({ "lam", "x", A, x }, y))
check("let x : Nat := 1; let y : Nat := x; y", app({ "lam", "x", nat, app({ "lam", "y", nat, y }, x) }, one))

check("-- empty\n/- /- admit -/ -/", {}, true)
check(
	[[
/- header
/- nested -/ -/
def Foo.f' (A B : Prop) (x : A) : A := x
theorem t : A -> A := by
  intro h -- no arguments leak into the next tactic
  exact h
example (A : Prop) : A → A := fun (h : A) => h
#check Foo.f' A B x
#reduce f
  (x y)
#eval 1 + 1
#print Foo.f'
]],
	{
		{
			kind = "def",
			name = "Foo.f'",
			binders = { { "A", prop }, { "B", prop }, { "x", A } },
			type = A,
			value = x,
			line = 3,
		},
		{
			kind = "theorem",
			name = "t",
			binders = {},
			type = arrow(A, A),
			tactics = { { "intro", "h" }, { "exact", h } },
			line = 4,
		},
		{ kind = "example", binders = { { "A", prop } }, type = arrow(A, A), value = { "lam", "h", A, h }, line = 7 },
		{ kind = "#check", binders = {}, value = app(app(app(id("Foo.f'"), A), B), x), line = 8 },
		{ kind = "#reduce", binders = {}, value = app(f, app(x, y)), line = 9 },
		{ kind = "#eval", binders = {}, value = op("Nat.add", one, one), line = 11 },
		{ kind = "#print", binders = {}, name = "Foo.f'", line = 12 },
	},
	true
)
check(
	[[
example : A := by intro x y; have h : B x := f x y
  rw [h, ← f x,
      <- y]; apply f x
  induction x; cases h; exists (f
    x); assumption
  constructor; left; right; rfl; symm; auto; trivial
  exact let x : Nat := 1; x
]],
	{
		{
			kind = "example",
			binders = {},
			type = A,
			line = 1,
			tactics = {
				{ "intro", "x", "y" },
				{ "have", "h", app(B, x), app(app(f, x), y) },
				{ "rw", { false, h }, { true, app(f, x) }, { true, y } },
				{ "apply", app(f, x) },
				{ "induction", x },
				{ "cases", h },
				{ "exists", app(f, x) },
				{ "assumption" },
				{ "constructor" },
				{ "left" },
				{ "right" },
				{ "rfl" },
				{ "symm" },
				{ "auto" },
				{ "trivial" },
				{ "exact", app({ "lam", "x", nat, x }, one) },
			},
		},
	},
	true
)
check("#check A\r\n-- skip\r\n#eval 1", {
	{ kind = "#check", binders = {}, value = A, line = 1 },
	{ kind = "#eval", binders = {}, value = one, line = 3 },
}, true)

rejects("", "1:1")
rejects("x )", "1:3")
rejects("x ; y", "1:3")
rejects("x = y = z", "1:7")
rejects("α → β + @", "1:9")
rejects("A\n  /- /- nested -/", "2:3")
rejects("x -- comment\n+", "2:2")
rejects("(f x", "1:5")
rejects("Foo..bar", "1:5")
rejects("∀ (x : A) x", "1:11")
rejects("fun (x) => x", "1:7")
rejects("Sort", "1:5")
rejects("let x := 1; x", "1:7")
rejects("9007199254740993", "1:1")
rejects("α.sorry", "1:3")
rejects("admit", "1:1")
rejects("\255", "1:1")
rejects("def x := 1", "1:7", true)
rejects("theorem t : A := sorry", "1:18", true)
rejects("#check x\ngarbage", "2:1", true)
rejects("#print f x", "1:10", true)
rejects("#foo x", "1:1", true)
rejects("example : A := by", "1:18", true)
rejects("example : A := by admit", "1:19", true)
rejects("example : A := by exact\n  trivial", "2:3", true)
rejects("example : A := by rfl exact h", "1:23", true)
rejects("example : A := by rfl;", "1:23", true)
rejects("example : A := by rw []", "1:23", true)
rejects("example : A := by rw [h,]", "1:25", true)
rejects("example : A := by have h := x", "1:26", true)
rejects("example : A := by intro x\n  mystery", "2:3", true)
rejects("example : A := by exact x\n  unknown", "2:3", true)

print(`parser: {count} tests passed`)
