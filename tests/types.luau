--!strict
-- Studio consumers should see these aliases on the single-file build.
local luan = require("../dist/luan")
local db: luan.Session = luan.new()
local proof: luan.Result = db:inspect("Nat.add_comm")
local ok, steps: {luan.Step}, why = db:trace("example : True := by trivial")
local value: number = db:evalNat("Nat.succ", 2)
assert(ok and why == nil and steps[1].goal == "True" and proof.kind == "theorem" and value == 3)
