# luan agent handbook

Use this as a working reference for **writing, checking, debugging and integrating proofs** with `luan` 0.1.0. Start with the task, not the tactic. A proof of the wrong model is usually more expensive than a type error.

## 1. Choose the execution path

| Required outcome | Use | Evidence to return |
| --- | --- | --- |
| Check a small proposition in a Roblox Script | Native `luan.new()` and `db:run` | Statement, checked declaration and a negative control |
| Compute an in-game number using the definition you proved something about | `def` plus `db:evalNat` | Theorem plus actual calls at representative boundaries |
| Explore an unfinished proof | `db:trace` or `db:fork()` | Last attempted goal, context and precise error |
| Validate the **same text** with official Lean | Stay in the intersection; run both tools on a single `.lean` file | File name, versions and two successful checks |
| Use `omega`, Mathlib, custom inductives, macros, typeclasses or native Lean tactics | Official Lean in a provisioned development environment | Actual Lean diagnostics, assumptions and tests of exported values |
| Produce fixed game settings from Lean | [Official exporter](docs/official.md) | Generated table, source hash, Lean version and checked example values |

The native path is an independent calculus implemented in Luau. Do not assume that source accepted by either checker passes the other. Never describe a native result as “verified by Lean 4” unless Lean 4 actually checked that statement. A Luau program which happens to compute similar values is not automatically covered by the theorem.

## 2. Establish the contract before writing source

1. Identify inputs and units. Is `rate = 2` a multiplier, two percent, or two coins per level? Distinguish a natural from a signed value or a decimal.
2. Name the function, property and quantifiers. Replace “always correct” with a concrete equation or implication. Identify which facts are hypotheses and where callers establish them.
3. State the operational limits separately. A theorem over natural numbers does not prove a fuel bound, a Roblox frame budget, or exact floating-point representation outside the supported range.
4. Pick one authoritative definition. For small numbers pass data to `evalNat`; never interpolate player strings into source. For a fast production reimplementation, write a differential test and **label the gap**.
5. Include a falsification case. Change an output, swap two unequal quantities, or remove a necessary hypothesis. Confirm rejection for the intended reason, not a syntax error.
6. Keep scripts, proofs and inputs under developer control. Never pipe chat, RemoteEvent text, or arbitrary downloaded source into a checker. Lean elaboration can perform IO. Native fuel cannot isolate hostile inputs.

### Example contract: rewards

`payout base multiplier bonus = base * multiplier + bonus`. At the standard rate, multiplier is one and bonus is zero. The theorem below concerns this case only. It does not establish that a player earned the reward, that the server applied it once, or that a datastore write succeeded.

```luau
local luan = require(game:GetService("ReplicatedStorage"):WaitForChild("luan"))
local db = luan.new()
db:run([[
  def payout (base multiplier bonus : Nat) : Nat := base * multiplier + bonus
  theorem standardRate (base : Nat) : payout base 1 0 = base := by
    exact Nat.mul_one base
]])
assert(db:check("standardRate 23", "payout 23 1 0 = 23"))
assert(db:evalNat("payout", 23, 1, 0) == 23)
assert(db:evalNat("payout", 23, 2, 5) == 51)
local ok, why = db:tryRun("example : payout 23 2 5 = 52 := by rfl")
assert(not ok and string.find(tostring(why), "rfl failed", 1, true))
```

Everything below assumes a fresh `db` unless it explicitly refers to a previous declaration. For local Luau CLI scripts at the repository root use `local luan = require("./dist/luan")`. In `tests/` use `require("../dist/luan")`. In Studio require the instance, not a filesystem path.

## 3. Session lifecycle and API

`require` returns the same module per Luau environment. The public module and session tables are frozen. The **environment behind each session changes** on successful declarations. A server and client do not share a session or proof state. Requiring a second time is not a reset; call `luan.new()`.

Use dot syntax for `luan.new()` and colon syntax for session methods. `luan.version` is a string. Exported type aliases for typed clients: `luan.Session`, `luan.Result`, `luan.Step`. Check `tests/types.luau` before changing them.

### Mutating calls

- `db:run(source)` parses the whole batch and checks commands in order against a staged environment. Earlier declarations are visible to later commands. Results are ordered, one per command. Any error rolls back **all** declarations in the batch. Success replaces the previous environment. Empty input or comments alone yield an empty array, not a proven theorem.
- `db:tryRun(source)` uses exactly the same path. Success returns `true, results` **and commits**. Failure returns `false, message`. Test the boolean, not the truthiness of `message`.
- A name can be declared only once in a session. To iterate on the same declaration create a new child of an unchanged base. A theorem is opaque to reduction even though inspection can print its body. A `def` is transparent. An `example` is checked but never stored.

### Read-only calls

| Call | Input and return | Typical mistake |
| --- | --- | --- |
| `db:infer(expr)` | One expression; returns its printed type | Passing `#check x` instead of `x` |
| `db:check(expr, expected)` | Two expression strings; returns `true` or throws | Expecting `false` on mismatch; use `pcall` |
| `db:defEq(left, right)` | Checks both terms, then compares types and values by conversion | Using it for mathematical equality that requires a theorem |
| `db:eval(expr)` | Normal form as a display string | Using `tonumber` on a proof or function |
| `db:evalNat(expr, ...args)` | Applies zero or more Luau natural numbers to the parsed expression, checks the result has type `Nat`, and returns a numeric literal | Passing strings, fractions or a partial application |
| `db:inspect(name)` | One declaration's `Result`, including printed body if available | Treating the diagnostic rendering as reparseable source |
| `db:names()` | Sorted array of available declarations, including prelude entries | Looking for syntax forms such as `Nat.rec` here |
| `db:fork()` | New session sharing the current immutable declaration snapshot and fuel setting | Expecting later parent edits to propagate |
| `db:trace(source)` | `boolean, {Step}, string?`; always discards staged edits | Expecting successful traces to install definitions |

Query results are detached descriptions, not handles to the kernel. A result has `kind`, `type`, optional `name`, optional `value`. For `def`, `theorem`, `example`, the direct result has no body; use `inspect` for a named declaration. `#print` returns the inspected declaration's kind, not `"#print"`. Primitive entries have kind `primitive` and no body. `#check` returns type information only. `#eval` and `#reduce` have the same semantics here and include the printed normal form. Neither executes Luau or Lean IO.

```luau
local sandbox = db:fork()
local results = sandbox:run([[
  def twice (n : Nat) : Nat := n + n
  #check twice
  #reduce twice 9
  #print twice
]])
assert(results[3].value == "18")
assert(results[4].kind == "def")
assert(not pcall(db.inspect, db, "twice"))
```

### Error handling

For Luau calls other than `tryRun` and `trace`, use `pcall(db.check, db, expression, expected)` or a closure. Do not discard a failed `pcall` and install a fallback theorem. Keep the source and command index in test reports. Parser errors start with `line:column`; elaboration and checking errors identify the command line and declaration or command name. A line inside a Luau long string is relative to the actual string, not the surrounding file.

## 4. Native language reference

This is a guide to supported syntax, not a grammar for full Lean. `name` is an identifier, not a quoted string. Examples use one command per line. Commands may have indented continuation lines. Inside a tactic block use one tactic per line or separate tactics with `;`. Do not put a semicolon after the last tactic. Semicolons do **not** distribute tactics over all goals.

```text
def NAME BINDERS : TYPE := TERM
theorem NAME BINDERS : PROPOSITION := TERM
example BINDERS : TYPE := TERM
-- Replace TERM with by followed by a nonempty tactic script if needed.
#check TERM
#reduce TERM
#eval TERM
#print NAME

BINDERS: zero or more groups like (A : Type) (x y : A)
TERM:    NAME | NATURAL | Prop | Type | Type n | Sort n | (TERM)
         fun (x : A) => body       -- also λ and ⇒
         ∀ (x : A), body           -- also forall
         let x : A := value; body  -- type and semicolon required
         f x y                     -- left-associated application
         Nat.rec motive base step n
```

- `--` comments run to end of line. `/- ... -/` comments nest. Names support qualified paths, apostrophes and selected Unicode letters and subscripts. Dots are part of names, not projection syntax. `h.left` is a name, not a field access.
- Type annotations are required on binders, definition results and local `let` bindings. `fun` and `∀` also accept a single unparenthesized typed group. Grouped binder types are resolved once in the preceding scope. Use separate groups for dependencies. Avoid name shadowing in generated code.
- `_` is anonymous, not a hole. `sorry` and `admit` are rejected. There is no `axiom` declaration, metavariable syntax, `import`, `namespace`, structure syntax, pattern matching, tactic bullet syntax or automatic implicit-argument insertion. `Nat.rec`, `Nat.add`, `Nat.mul`, `And`, `Or`, `Not` and `Iff` cannot be rebound locally.
- Precedence from strongest to weakest: application, `*`, `+`, `=`, `¬` (includes equality), `∧`, `∨`, `→`, `↔`. Arithmetic associates left; the binary logical operators associate right. Parenthesize chained equalities and mixed implications explicitly. Use `f (x + y)`; `f x + y` adds to the result.
- ASCII equivalents: `->`, `<->`, `&&`, `||`, `~`, `forall`, `<-` in `rw`. In Luau, prefer long bracket strings to avoid double escaping. If source contains `]]`, use `[=[...]=]` or a longer delimiter.

### Types and computation

`Prop = Sort 0`, `Type = Type 0 = Sort 1`, and `Type n = Sort (n+1)` as notation. A sort lives one level higher. There is no general cumulative coercion. Native `Sort` inputs are checked up to 65535; use small concrete levels. There are no level variables. Function types `A → B` are nondependent products. `∀ (x : A), B x` is a dependent product. If `B x` is a proposition the whole product is a proposition, even when quantifying over a type. Otherwise its level is the maximum of the two levels.

```lean
def mapResult (A B : Type) (f : A → B) (x : A) : B := f x
def applyAt (A : Type) (P : A → Type) (f : ∀ (x : A), P x) (x : A) : P x := f x
example : mapResult Nat Nat Nat.succ 3 = 4 := by rfl
example (P : Prop) : P → P := fun (h : P) => h
```

`db:defEq` compares by renaming bound variables, beta reduction, unfolding transparent definitions and computing the native recursor, equality transport and Nat arithmetic. No function extensionality, general eta rule, proof irrelevance rule, algebraic simplifier or arbitrary theorem database is used for conversion. Distinguish:

```luau
assert(db:defEq("fun (x : Nat) => x + 0", "fun (n : Nat) => n"))
assert(not db:defEq("fun (x : Nat) => 0 + x", "fun (n : Nat) => n"))
db:run("example (x : Nat) : 0 + x = x := Nat.zero_add x")
```

Literals are nonnegative decimal integers. `Nat.succ`, `Nat.add` and `Nat.mul` compute when constructors are visible. Addition and multiplication recurse on the **right** argument. `n + 0` reduces to `n`; `n + Nat.succ k` reduces to `Nat.succ (n + k)`. `n * 0` reduces to `0`; `n * Nat.succ k` reduces to `n * k + n`. No native subtraction, division, ordering notation, floats, negative literals or general recursion. A declaration cannot refer to itself.

### Structural recursion without a recursive definition

`Nat.rec` is special syntax when fully applied to four explicit arguments. Given `motive : Nat → Sort u`, pass `base : motive 0`, `step : ∀ (k : Nat), motive k → motive (Nat.succ k)`, then the natural argument. With a constant motive you get a fold. With a proposition-valued motive you get induction. Do not pass Lean's named implicit arguments.

```lean
def factorial (n : Nat) : Nat :=
  Nat.rec (fun (k : Nat) => Nat) 1 (fun (k acc : Nat) => (k + 1) * acc) n
example : factorial 0 = 1 := by rfl
example : factorial 6 = 720 := by rfl
```

The step receives the predecessor first, then the previous result. The example proves two instances, not the general correctness of factorial. Repeated use of `acc` can duplicate computation. Bound the input before evaluation.

## 5. Tactic playbook

The script is a linear, depth-first sequence. Each tactic consumes the current goal. If it creates subgoals, finish the first before starting the next. There is no `skip`, automatic insertion of missing proofs, trailing `done` or placeholder proof. Unsolved subgoals and unused steps both fail.

| Tactic | Use | Subgoals or limitations |
| --- | --- | --- |
| `intro a b` | Introduce a product or implication | One named local per binder; at least one name |
| `exact e` | Supply a term of the expected type | Explicit arguments, no unification holes |
| `assumption` | Find a local whose type converts to the goal | Searches newest first |
| `have h : T := e` | Bind a checked local fact | `e` must be a term, not a nested tactic script |
| `apply f` | Match a conclusion against the goal | First-order matching on application/equality; remaining arguments in binder order |
| `constructor` | Build `True`, `And` or `Iff` | Zero goals, two conjuncts, or forward then reverse implication |
| `left`, `right` | Introduce `Or` | Prove the chosen branch |
| `exists e` | Introduce `Exists A P` | Check `e : A`, then prove `P e` |
| `cases h` | Eliminate `And`, `Or`, `Exists` or `False` into `Prop` | Introduce branch variables yourself; see below |
| `rfl` | Prove equality by conversion | No rewriting by hypotheses |
| `symm` | Reverse an equality goal | Provide proof of reversed equality |
| `rw [h, ← k]` | Rewrite left-to-right by `h`, right-to-left by `k` | Instantiate rules first. Rewrites goal, not local hypotheses |
| `induction n` | Eliminate a local `Nat` | Base, then `intro k ih` and step; no automatic generalization |
| `trivial`, `auto` | Bounded constructive proof search | Depth 1 and 8 respectively; failure is not disproof |

### Apply and local facts

```lean
theorem transportFact (P Q R : Prop) (f : P → Q) (g : Q → R) : P → R := by
  intro p
  have q : Q := f p
  apply g
  exact q

example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by
  apply And.intro
  exact p
  exact q
```

`apply And.intro` can recover the proposition arguments from `And P Q`. If a variable occurs only in a premise or a higher-order unification problem, write an explicit partial application. Prefer `exact And.intro P Q p q` when all arguments are already available.

### Case analysis

`cases` on a conjunction produces one branch with two premises. A disjunction produces two branches with one premise each, left first. An existential produces the witness followed by evidence. `False` closes a proposition goal. This form does not split `Nat` or destruct arbitrary structures.

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h
  intro p
  right
  exact p
  intro q
  left
  exact q

example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  cases h
  intro p q
  constructor
  exact q
  exact p

example : Exists Nat (fun (n : Nat) => n + 1 = 5) := by
  exists 4
  rfl

example (P : Nat → Prop) (h : Exists Nat P) (Q : Prop) (f : ∀ (n : Nat), P n → Q) : Q := by
  cases h
  intro n hn
  exact f n hn
```

### Equality and transport

Rewriting uses a checked family of types. The rule must already have equality type. `rw [Nat.add_comm]` is not sufficient; pass `rw [Nat.add_comm a b]`. All matching occurrences are replaced, with a normalized-goal retry when no occurrence is found. The tactic tries reflexivity after the **last** rule. If it closes the goal, adding `rfl` causes an unused-step error. A dependent rewrite may require a more precise intermediate theorem when the inferred motive is ill-typed.

```lean
example (x y : Nat) (h : x = y) (P : Nat → Prop) (px : P x) : P y := by
  rw [← h]
  exact px

example (a b c : Nat) : a + b + c = a + (c + b) := by
  rw [Nat.add_assoc a b c, Nat.add_comm b c]

example (x y : Nat) (h : x = y) : Nat.succ x = Nat.succ y := by
  exact congrArg Nat Nat Nat.succ x y h
```

### Induction and automation

```lean
theorem zeroStart (n : Nat) : 0 + n = n := by
  induction n
  rfl
  intro k ih
  rw [ih]

example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by auto
```

In the successor case `ih : 0 + k = k`. Computation exposes `Nat.succ (0 + k)` on the left. Rewriting with `ih` closes the equation. If other hypotheses depend on `n`, move them into the target using `∀` or implication **before** invoking induction. The tactic constructs a motive from the goal and does not generalize the context for you.

`auto` tries locals, reflexivity, introduction, selected constructors, projections, contradiction from `False`, and application of local products. It is neither classical nor complete. A failed `auto` does not show that a proposition is false. Prefer short explicit proofs for long-term maintenance, especially if search consumes substantial fuel.

## 6. Discover the prelude rather than guessing

```luau
for _, name in ipairs(db:names()) do
    local item = db:inspect(name)
    print(item.kind, name, item.type)
end
```

Read `src/Main.luau` for the checked prelude. These are the principal calling conventions; arguments normally implicit in Lean often need to be explicit here.

| Family | Examples of complete applications |
| --- | --- |
| Functions | `id Nat 5`, `compose Nat Nat Nat Nat.succ Nat.succ 3` |
| Truth and negation | `True.intro`, `False.elim P h`, `Not P` |
| Conjunction | `And.intro P Q p q`, `And.left P Q h`, `And.right P Q h` |
| Disjunction and equivalence | `Or.inl P Q p`, `Or.inr P Q q`, `Iff.intro P Q f g` |
| Existential | `Exists A P`, `Exists.intro A P x hx` for `A : Type` |
| Equality | `Eq.refl A x`, `Eq.symm A x y h`, `Eq.trans A x y z h k`, `congrArg A B f x y h` |
| Naturals | `Nat.zero`, `Nat.succ n`, `Nat.add m n`, `Nat.mul m n` |
| Addition lemmas | `Nat.add_zero x`, `Nat.zero_add x`, `Nat.add_succ x y`, `Nat.succ_add x y`, `Nat.add_assoc x y z`, `Nat.add_comm x y` |
| Multiplication lemmas | `Nat.mul_zero x`, `Nat.zero_mul x`, `Nat.mul_one x` |

`And`, `Or`, `Iff`, `True`, `False`, `Not` and `Exists` are impredicative encodings, not Lean's inductive implementations. For example `And P Q` unfolds to `∀ (R : Prop), (P → Q → R) → R`. Its eliminator can be written as a function application. This explains verbose normalized types and why `cases` restricts the result to `Prop`. Prefer `infer` over `eval` to inspect the surface type.

## 7. Debug systematically

```luau
local ok, steps, why = db:trace([[
  example (P Q : Prop) : P → Q := by
    intro h
    exact h
]])
assert(not ok)
for i, step in ipairs(steps) do
    print(i, step.tactic, table.concat(step.context, ", "), step.goal)
end
print(why)
```

Steps record the context and goal **before** each explicit tactic. Internal `auto` search branches do not appear. A syntax error can produce zero steps. The last step may be valid if a later subgoal was not supplied. Tracing spends additional fuel rendering snapshots; a near-limit proof can pass `run` but fail `trace`.

| Diagnostic | Check first | Repair |
| --- | --- | --- |
| `expected command` | Did you pass an expression to `run`? | Use `infer`, `eval` or `#check` |
| `unknown name` | Spelling, scope and earlier batch rollback | Inspect `names()`; reinstall the prerequisite batch |
| `duplicate or reserved name` | Did a prior `tryRun` succeed? | Fork an unmodified baseline or use a fresh name |
| `expected a type` | Is a value in a type position? | Inspect `infer`; distinguish `Nat`, `0`, and `0 = 0` |
| `expected function` | Arity, ordering, missing parentheses | Apply one argument at a time and inspect intermediate types |
| `type mismatch` | Actual versus expected; missing explicit parameters | Check smaller closed terms or use `trace` for open goals |
| `rfl failed` | Is a variable blocking reduction? | Inspect both sides; use a lemma or induction |
| `pattern not found` | Direction and instantiated arguments | Reverse the equality or target a visible subterm |
| `unsolved goal` | Last constructor, case or induction | Finish its remaining branches depth first |
| `no goals left` | Did `rw` or `auto` close the goal? | Remove the redundant tactic |
| `work limit exceeded` | Search depth, large symbolic numerals, repeated reduction | Split proofs, use explicit terms, shrink inputs or move work offline |

When an expected rejection passes, stop relying on the disputed rule. Save the smallest reproducer, module version, inputs and reason it should fail. Test the source and bundle separately. Do not “repair” a rejection test by weakening its claim.

## 8. Roblox deployment and performance

- Load the single-file build once. A server-only ruleset belongs in `ServerStorage` or server-owned code. Replicating the library does not make client results trustworthy.
- Create and validate static declarations at initialization. For purely static results, prefer authoring-time checks and exported values. Avoid proofs, term construction and repeated parsing in render or simulation callbacks.
- `evalNat` still parses its expression and checks it every time. It is not a compiled closure. Cache small fixed results if appropriate. Test actual input sizes on target devices before using the evaluator on a hot path.
- `luan.new({fuel = 250000})` gives the default budget. Allowed values are integers `1..10000000`. Each top-level operation starts a new counter; commands in a single batch share it. The prelude uses a separate initialization budget. Fuel covers selected kernel and tactic work, not all parsing, allocation or string operations. It is not milliseconds.
- Each source string is limited to 65,536 bytes. Use smaller developer-controlled inputs. Large or deeply nested terms may hit Luau stack, memory or script limits even with fuel. Arithmetic supports exact natural numbers up to `2^53 - 1`; overflow during reduction is an error, not wrapping. Type checking alone need not evaluate the expression.
- Validate range, finiteness, integerness, ownership and authorization at the game boundary. If a check fails, do not award a value by default. Report a bounded diagnostic to the developer; don't expose internal source to clients.

## 9. Official Lean and interoperability

Run `node tests/shared.mjs` with `lean` and `luau` available. The script checks the same `examples/Shared.lean` bytes with both tools, then evaluates `payout` in Luau. It does not convert other programs. Keep shared files to named typed binders, explicit types, common notation and tactics actually supported on both sides. Check again after dependency changes.

For a full Lean proof, keep the source in a trusted Lean project. Resolve imported dependencies first. Use `#print axioms TheoremName` in Lean when auditing assumptions. Understand the difference between assumptions, axioms, compiler warnings and data serialization. A successful compiler invocation is not an axiom audit.

```sh
node tools/lean.mjs examples/Official.lean dist/official.luau
node tests/lean.mjs
```

The exporter invokes the executable named by `LEAN` or `lean`, checks with warnings treated as errors, and packages named integer fields from `LUAN_EXPORT` lines. Read [docs/official.md](docs/official.md) before designing new exports. On failure an older output may still exist; abort packaging. The frozen module contains data plus a version and source digest. It does not contain a kernel-checked proof of the output text. Check the mapping independently, especially when changing units or field names.

## 10. Maintaining luan itself

| File | Responsibility | Invariant |
| --- | --- | --- |
| `src/Parser.luau` | Tokenization, positions, precedence and raw syntax | Consume all input. Preserve shared domain identity for grouped binders. Never discard unknown tactics |
| `src/Tactics.luau` | Resolve names; lower expressions and tactics to terms | Search and matching may fail. Neither can certify its own result |
| `src/Kernel.luau` | Context lookup, substitution, conversion, checking, recursor and transport | No parsing, user callbacks or tactic success flags. Reject unknown tags and escaped variables |
| `src/Main.luau` | Check prelude, abstract binders, check closed declarations, manage sessions | Install only after successful checking. Do not leak internal tables |
| `tools/build.mjs` | Assemble modules and public type aliases deterministically | No dynamic `require`, filesystem or build dependency at runtime |
| `dist/luan.luau` | Generated public artifact | Regenerate; never patch manually |

Core terms are internal arrays. Variables compare by table identity; their names are only for resolution and display. A context has an ordered variable list and a variable-to-type map. Types of arguments, recursor motives and equality endpoints are checked by the kernel. Capture avoidance matters when the same transparent definition unfolds twice. Freshen colliding binder identities. Do not use strings as variable keys in substitution.

To add a tactic, specify its input grammar, required goal shape, subgoal order and proof-term construction. Prefer an existing eliminator to a new trusted primitive. Add a negative case where every premise but one is available. Recheck the closed proof even if intermediate goals were checked. A new kernel tag needs traversal, substitution, conversion, printing, inference and reduction tests; update the child ranges in `Kernel.map`. Specify which fields are metadata, not child terms. Verify that no user-supplied term can bypass the rule.

Before handing off a change:

1. Run `node tools/build.mjs`, then `node tools/build.mjs --check`.
2. Run `luau-analyze src tests examples/Quickstart.luau dist/luan.luau`.
3. Run `luau tests/parser.luau`, `luau tests/kernel.luau`, `luau tests/types.luau`, `luau tests/run.luau`. The last runs the same suite and quickstart against source and bundle.
4. Run `node tests/docs.mjs` to exercise native guide snippets. For dual-engine claims run `node tests/shared.mjs`. For export changes run `node tests/lean.mjs` with the actual toolchains. Report skips explicitly.
5. Build `rojo build -o dist/luan.rbxm`. Check that it contains one ModuleScript called `luan`. If verifying in Studio, use a disposable test object and do not publish a game.
6. Report the exact statement, engine, checked artifact and limits. Separate proof success from game integration tests. Do not claim complete Lean compatibility or formal verification of the checker itself.
