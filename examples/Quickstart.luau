-- Luau | Quickstart.luau | pass the required luan module to this function.
return function(luan)
	local db = luan.new()
	db:run([[
        def reward (coins bonus : Nat) : Nat := coins + bonus
        theorem noBonus (coins : Nat) : reward coins 0 = coins := by rfl

        theorem zeroStart (n : Nat) : 0 + n = n := by
          induction n
          rfl
          intro k ih
          exact congrArg Nat Nat Nat.succ (0 + k) k ih
    ]])
	assert(db:eval("reward 40 2") == "42")
	assert(db:check("zeroStart 8", "0 + 8 = 8"))
	local ok, diagnostic = db:tryRun("example : 2 + 2 = 5 := by rfl")
	assert(not ok, diagnostic)
	return db
end
