-- Luau | suite.luau | common black-box contract for source and bundled modules.
return function(luan)
	local count = 0
	local function test(name, run)
		local ok, err = pcall(run, luan.new())
		if not ok then
			error(name .. ": " .. tostring(err), 0)
		end
		count += 1
	end
	local function rejects(db, src, fragment)
		local ok, why = db:tryRun(src)
		assert(not ok, "should reject: " .. src)
		assert(type(why) == "string" and #why > 0)
		if fragment then
			assert(why:find(fragment, 1, true), why)
		end
	end
	test("universes", function(db)
		assert(db:infer("Prop") == "Type")
		assert(db:infer("Type 3") == "Type 4")
		assert(db:infer("∀ (P : Prop), P → P") == "Prop")
		assert(db:infer("∀ (A : Type), A → A") == "Type 1")
		rejects(db, "def paradox : Type := Type", "type mismatch")
	end)
	test("dependent identity", function(db)
		db:run("def identity (A : Type) (x : A) : A := x")
		assert(db:check("identity Nat 4", "Nat"))
		assert(db:eval("identity (Nat → Nat) Nat.succ 6") == "7")
		rejects(db, "#check identity Prop Nat")
	end)
	test("alpha and capture avoidance", function(db)
		assert(db:defEq("fun (x : Nat) => x", "fun (y : Nat) => y"))
		assert(not db:defEq("fun (x y : Nat) => x", "fun (x y : Nat) => y"))
		db:run("example (y : Nat) : (fun (x y : Nat) => x) y 3 = y := by rfl")
		rejects(db, "example (y : Nat) : (fun (x y : Nat) => x) y 3 = 3 := by rfl")
	end)
	test("symbolic arithmetic", function(db)
		db:run("example (x : Nat) : x + 1 = Nat.succ x := by rfl")
		assert(db:eval("2 + 3 * 4") == "14")
		assert(not db:defEq("2", "3"))
		rejects(db, "example (x : Nat) : 0 + x = x := by rfl")
	end)
	test("dependent recursor", function(db)
		db:run([[
          def factorial (n : Nat) : Nat := Nat.rec (fun (k : Nat) => Nat) 1 (fun (k acc : Nat) => (k + 1) * acc) n
          example : factorial 6 = 720 := by rfl
        ]])
		assert(db:eval("factorial 0") == "1")
		rejects(db, "#check Nat.rec (fun (n : Nat) => Nat) True.intro (fun (n a : Nat) => n) 2")
	end)
	test("logical search", function(db)
		db:run([[
          example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by auto
          example (P Q : Prop) : P ∧ Q → Q ∧ P := by auto
          example (P Q : Prop) : P → Q ∨ P := by auto
          example (P : Prop) : P ↔ P := by auto
          example : True := by trivial
        ]])
		rejects(db, "example (P : Prop) : P := by auto")
		rejects(db, "example (P : Prop) : P ∨ ¬ P := by auto")
	end)
	test("apply and have", function(db)
		db:run([[
          theorem transfer (P Q : Prop) (f : P → Q) (p : P) : Q := by
            have q : Q := f p
            exact q
          example (P Q : Prop) : (P → Q) → P → Q := by
            intro f p
            apply f
            assumption
          example (P Q : Prop) (p : P) (q : Q) : And P Q := by
            apply And.intro
            exact p
            exact q
        ]])
		rejects(db, "example (P Q : Prop) (h : P) : Q := by exact h", "type mismatch")
	end)
	test("constructor and cases", function(db)
		db:run([[
          example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
            cases h
            intro p q
            constructor
            exact q
            exact p
          example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
            cases h
            intro p
            right
            exact p
            intro q
            left
            exact q
        ]])
	end)
	test("existential", function(db)
		db:run([[
          theorem witness : Exists Nat (fun (n : Nat) => n + 1 = 5) := by
            exists 4
            rfl
          example (P : Nat → Prop) (h : Exists Nat P) (Q : Prop) (f : ∀ (n : Nat), P n → Q) : Q := by
            cases h
            intro n hn
            exact f n hn
        ]])
		rejects(db, "example : Exists Nat (fun (n : Nat) => n = 2) := by exists 3; rfl")
	end)
	test("equality elimination", function(db)
		db:run([[
          example (x y : Nat) (h : x = y) : y = x := by symm; exact h
          example (x y : Nat) (h : x = y) (P : Nat → Prop) (p : P x) : P y := by rw [← h]; exact p
          example (a b c : Nat) (h : a = b) (k : b = c) : a * a = c * c := by rw [h, k]
        ]])
		rejects(db, "example (a b : Nat) (h : a = b) : b = 7 := by rw [h]", "pattern not found")
	end)
	test("induction step cannot be skipped", function(db)
		rejects(db, "example (n : Nat) : n = 0 := by induction n; rfl", "unsolved goal")
		rejects(db, "example (n : Nat) : n = 0 := by induction n; rfl; intro k ih; exact ih")
	end)
	test("inspection", function(db)
		local result = db:run("def double (n : Nat) : Nat := n * 2\n#check double\n#eval double 5\n#print double")
		assert(#result == 4 and result[2].type == "∀ (n : Nat), Nat" and result[3].value == "10")
		assert(result[4].value == db:inspect("double").value)
		result[4].type = "False"
		assert(db:infer("double 0") == "Nat")
	end)
	test("atomic batch", function(db)
		rejects(db, "def a : Nat := 1\ntheorem broken : False := True.intro", "line 2")
		rejects(db, "#check a", "unknown name")
		db:run("def a : Nat := 2")
		rejects(db, "def a : Nat := 3", "duplicate")
		assert(db:eval("a") == "2")
	end)
	test("fork isolation", function(db)
		db:run("def a : Nat := 0")
		local copy = db:fork()
		db:run("def b : Nat := 1")
		copy:run("def b : Nat := 2")
		assert(copy:eval("a + b") == "2" and db:eval("b") == "1")
		rejects(luan.new(), "#check a")
	end)
	test("no free proof holes", function(db)
		for _, bad in ipairs({
			"axiom fake : False",
			"theorem fake : False := sorry",
			"example : False := by admit",
			"theorem x : Nat := 0",
			"#check 3 = True",
			"def loop : Nat := loop",
			"example : True := by trivial; rfl",
			"example : False := by intro h; exact h",
		}) do
			rejects(db, bad)
		end
	end)
	test("integer range", function(db)
		assert(db:eval("9007199254740991") == "9007199254740991")
		rejects(db, "#eval 9007199254740991 + 1")
		rejects(db, "#eval 9007199254740992")
	end)
	test("numeric API", function(db)
		db:run("def payout (base multiplier bonus : Nat) : Nat := base * multiplier + bonus")
		assert(db:evalNat("payout", 40, 2, 5) == 85)
		assert(db:evalNat("Nat.succ", 4) == 5)
		assert(not pcall(db.evalNat, db, "True.intro"))
		for _, n in ipairs({ -1, 0.25, 0 / 0, math.huge, "5" }) do
			assert(not pcall(db.evalNat, db, "Nat.succ", n))
		end
	end)
	test("trace is a dry run", function(db)
		local ok, steps, why = db:trace("theorem sample (P : Prop) : P → P := by intro h; exact h")
		assert(ok and #steps == 2 and not why)
		assert(steps[2].context[2] == "h : P" and steps[2].goal == "P")
		rejects(db, "#check sample")
		ok, steps, why = db:trace("example : False := by rfl")
		assert(not ok and steps[1].goal == "False" and why)
	end)
	test("verified arithmetic library", function(db)
		db:run([[
          example (x y z : Nat) : (x + y) + z = x + (z + y) := by
            rw [Nat.add_assoc x y z, Nat.add_comm y z]
          example (x : Nat) : x * 1 = x := by apply Nat.mul_one
        ]])
	end)
	test("reused definition binders", function(db)
		db:run("def f (g : Nat → Nat) (x : Nat) : Nat := g x")
		local nested = "f (fun (u : Nat) => f (fun (i : Nat) => u) 0)"
		assert(db:defEq(nested, "fun (x : Nat) => x"))
		assert(db:eval(nested) == "fun (x : Nat) => x")
	end)
	test("fixed notation", function(db)
		rejects(
			db,
			"example : (let Nat.add : Nat → Nat → Nat := fun (x y : Nat) => 0; 1 + 1 = 0) := by rfl",
			"reserved binder"
		)
		rejects(
			db,
			"example (Nat.rec : Nat) : Nat.rec (fun (n : Nat) => Nat) 0 (fun (n a : Nat) => a) 0 = 0 := by rfl",
			"reserved binder"
		)
		rejects(db, "example (P : Prop) : P → P := by intro Not; exact Not", "reserved binder")
	end)
	test("grouped domain scope", function(db)
		db:run("def P : Type := Prop")
		rejects(db, "theorem t (P h : P) : P := h", "type mismatch")
		rejects(db, "example : ∀ (P h : P), P := fun (P h : P) => h", "type mismatch")
		db:run("example (P : P) (h : P) : P := h")
	end)
	test("reducible hypotheses", function(db)
		db:run("example (P : Prop) (h : ¬ P) (p : P) : False := by apply h; exact p")
		db:run("example : Exists Nat (fun (n : Nat) => True) := by exists 0; constructor")
	end)
	test("limits", function(db)
		rejects(luan.new({ fuel = 3 }), "#reduce 4 * 4", "work limit")
		rejects(db, string.rep(" ", 65537), "65536")
		assert(not pcall(luan.new, { fuel = 0 }))
	end)
	return count
end
