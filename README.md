# vrp-lean

Machine-checked proofs about vehicle routing problems, in Lean 4 with Mathlib.

## What is proved

| Statement | Declaration |
|---|---|
| The Miller-Tucker-Zemlin constraints have a solution `u` exactly when the chosen arcs contain no subtour | `VRP.exists_mtz_iff` |
| The same with `u` between 1 and `n` | `VRP.exists_mtz_bounded_iff` |
| Every feasible set of routes satisfies the constraints | `VRP.Instance.Feasible.exists_mtz` |
| Arcs with at most one successor and one predecessor per customer, and no cycle, are the arcs of a set of routes | `VRP.exists_routes` |
| With positive demands, the solutions of the two-index model with load variables are exactly the feasible sets of routes | `VRP.model_iff` |

The constraints are `u i - u j + M * x i j ≤ M - 1` for `i ≠ j`, with `M` at least the number `n` of customers. `M = n`
is the classical form and `M = n + 1` gives `u i - u j + (n + 1) * x i j ≤ n` (`VRP.mtz_succ_iff`).

These results are classical (Miller, Tucker and Zemlin, 1960). They are the base for what follows.

## Not here yet

- Costs and a limit on the number of vehicles.
- Time windows.
- Relaxations of routing problems with time-dependent costs.

## Check it

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
  Mathlib.Tactic.NormNum Mathlib.Data.Finset.Max Mathlib.Data.List.Nodup Mathlib.Data.Rat.Defs
lake build
lake test
```

Naming the modules downloads a small part of Mathlib instead of all of it. `lake test` runs small instances against the
definitions and fails if a theorem uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

Lean checks the proofs. Whether the definitions in `VrpLean/` say what they should is
for a reader to judge.

## AI use

The definitions and proofs were written with an AI assistant (Claude).
