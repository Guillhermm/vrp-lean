# vrp-lean

Machine-checked proofs about vehicle routing problems, in Lean 4 with Mathlib.

## What is proved

| File | Statement | Declaration |
|---|---|---|
| `MTZ` | The Miller-Tucker-Zemlin (MTZ) constraints have a solution `u` exactly when the chosen arcs contain no subtour | `VRP.exists_mtz_iff` |
| `MTZ` | The same with `u` between 1 and `n` | `VRP.exists_mtz_bounded_iff` |
| `MTZ` | Every feasible set of routes satisfies the MTZ constraints | `VRP.Instance.Feasible.exists_mtz` |
| `Decode` | Arcs with at most one successor and one predecessor per customer, and no cycle, are the arcs of a set of routes | `VRP.exists_routes` |
| `Model` | With positive demands, the arc variables that solve the two-index model with load variables are exactly those of the feasible sets of routes | `VRP.model_iff` |
| `TimeWindows` | A route has a valid schedule exactly when leaving as early as possible is on time | `VRP.exists_serves_iff` |
| `TimeWindows` | The same equivalence as `model_iff`, with time windows and big-M time constraints | `VRP.model_timeWindows_iff` |
| `CellNetwork` | In the cell relaxation of the interplanetary problem, each craft uses nothing or exactly one path from the depot to the depot that visits each target at most once | `VRP.CellFlow.shape` |
| `Validity` | Every solution of the interplanetary problem maps to a solution of its cell relaxation that costs no more | `VRP.Mission.Solution.relax` |
| `Validity` | So a lower bound for the relaxation is a lower bound for the problem, and if the relaxation has no solution neither has the problem | `VRP.Mission.bound_le`, `VRP.Mission.isEmpty_solution` |
| `Refinement` | Finer cells give bounds at least as good, if dropped pairs stay dropped and prices do not fall | `VRP.Refines.bound_le` |

The MTZ constraints are `u i - u j + M * x i j ≤ M - 1` for `i ≠ j`, with `M` at least the number `n` of customers.
`M = n` is the classical form and `M = n + 1` gives `u i - u j + (n + 1) * x i j ≤ n` (`VRP.mtz_succ_iff`).
In `Model` the variables count load instead of position: `u i - u j + Q * x i j ≤ Q - d j` with `d i ≤ u i ≤ Q`.
The number of vehicles is not limited in `Model` and `TimeWindows`; from `CellNetwork` on the crafts are given.

Everything up to `TimeWindows` is a classical fact about standard models. It is the base for the
files from `CellNetwork` on. In those the transfer cost is an arbitrary function: that the prices of the time cells are
below the real costs is a hypothesis (`Cells.price_le`), not something proved from orbital mechanics.

## Not here yet

- Costs in the classical models, and a limit on the number of vehicles there.
- That the bounds converge as the cells shrink.
- The transfer cost of orbital mechanics, and prices certified for it.

## Check it

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
  Mathlib.Tactic.NormNum Mathlib.Data.Finset.Max Mathlib.Data.List.Nodup \
  Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.Card Mathlib.Data.Rat.Defs
lake build
lake test
```

Naming the modules downloads a small part of Mathlib instead of all of it. `lake test` runs small instances against the
definitions and fails if a theorem uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

Lean checks the proofs. Whether the definitions in `VrpLean/` say what they should is
for a reader to judge.

## AI use

The definitions and proofs were written with an AI assistant (Claude).
