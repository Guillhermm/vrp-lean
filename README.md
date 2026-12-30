# VRP Lean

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
| `Refinement` | The optimum of the relaxation does not decrease with finer cells, if dropped pairs stay dropped and prices do not fall; any finer cells can be repaired to meet this | `VRP.Refines.bound_le`, `VRP.Cells.refines_refine` |
| `Plans` | The solutions of the relaxation correspond to lists of stops with a cell for each arrival and departure, at equal cost | `VRP.CellPlan.relax`, `VRP.CellRelaxation.exists_plan` |
| `Convergence` | As the cells shrink and the prices tighten, the optimum of the relaxation tends to that of the problem with a regularized cost, and never exceeds it | `VRP.tendsto_optimum`, `VRP.Cells.optimum_le` |
| `Convergence` | If the regularized problem has no solution, and the threshold or every budget is finite, neither has the relaxation once the cells are small enough | `VRP.eventually_infeasible` |
| `Exact` | The hypotheses of the convergence theorem can be met for any nonnegative cost | `VRP.exists_tight` |
| `Exact` | The regularized optimum is at most the real one, and the bounds converge to the real one if the cost is lower semicontinuous | `VRP.Mission.optimum_envelope_le`, `VRP.tendsto_optimum_of_lowerSemicontinuous` |
| `Hohmann` | Between circular orbits, given that an arc conserves energy and angular momentum, each squared burn is at least that of the Hohmann transfer, whatever the plane, shape and duration, and so is the total | `VRP.State.floor_inner`, `VRP.State.floor_outer`, `VRP.State.floor_total` |
| `Hohmann` | If every transfer costs at least the burns of some arc, the Hohmann cost is a valid floor for the prices | `VRP.Mission.ArcCost.hohmann_le`, `VRP.Cells.raise` |
| `Lambert` | For every value of the unknown of the Lancaster-Blanchard form, the two velocities share energy and angular momentum and the conic from the first position passes through the second, so each burn respects the Hohmann floor | `VRP.Lambert.through`, `VRP.Lambert.floor_each`, `VRP.Lambert.floor` |
| `TimeOfFlight` | The time of flight of the form strictly decreases in the unknown, across the parabolic case; every positive duration has exactly one root; two evaluations enclose the roots of a whole box | `VRP.Tof.strictAntiOn_TF`, `VRP.Tof.existsUnique_root`, `VRP.Tof.root_mem_box` |
| `LambertCost` | The cost of a transfer as a function of the two radii, the angle and the duration, and its Hohmann floor | `VRP.Lambert.transferCost`, `VRP.Lambert.unknown_spec`, `VRP.Lambert.hohmann_le_transferCost` |
| `Orbital` | The same cost in a mission, with the angle given by the dates and the motion of the bodies; prices raised to the Hohmann floor stay valid | `VRP.Bodies.cost`, `VRP.Bodies.hohmann_le_leg`, `VRP.Bodies.raise` |
| `RootRate` | The derivative of the time of flight in the unknown is strictly negative, at the parabola too, so the root is differentiable in the angle and the duration | `VRP.Tof.TFx_neg`, `VRP.Tof.hasDerivAt_root` |
| `CostRate` | Closed formulas for how fast the cost changes with the angle and the duration, and the box bounds they give; two evaluations enclose the unknown over a box | `VRP.Lambert.hasDerivAt_transferCost`, `VRP.Lambert.le_transferCost`, `VRP.Lambert.unknown_mem` |
| `Certificate` | Every number produced by the steps of the certified procedure (floor, enclosure, mean value, splitting) is a lower bound of the cost over its box, and prices obtained this way give valid cells | `VRP.Bodies.Certified.le`, `VRP.Bodies.cells` |
| `OrbitalValidity` | End to end: with certified prices, a bound for the relaxation is a bound for the problem with the orbital cost, and an infeasible relaxation means an infeasible problem | `VRP.Bodies.validity`, `VRP.Bodies.certified_iff` |
| `BoxBound` | A few computed values, with bounds on their error and on how fast the cost changes, give a lower bound over a whole box; bounds on pieces give a bound on the box | `VRP.sampled_bound`, `VRP.cover_bound` |

The MTZ constraints are `u i - u j + M * x i j ≤ M - 1` for `i ≠ j`, with `M` at least the number `n` of customers.
`M = n` is the classical form and `M = n + 1` gives `u i - u j + (n + 1) * x i j ≤ n` (`VRP.mtz_succ_iff`).
In `Model` the variables count load instead of position: `u i - u j + Q * x i j ≤ Q - d j` with `d i ≤ u i ≤ Q`.
The number of vehicles is not limited in `Model` and `TimeWindows`; from `CellNetwork` on the crafts are given.

Everything up to `TimeWindows` is a classical fact about standard models. It is the base for the
files from `CellNetwork` on. In those the transfer cost is an arbitrary function: that the prices of the time cells are
below the real costs (`Cells.price_le`) and that no usable pair is dropped (`Cells.safe_drop`) are hypotheses, not
something proved from orbital mechanics. `Cells.ofBoxes` states them over boxes of departure time and duration.

`Convergence` is over the real numbers. The regularized cost is the lower semicontinuous envelope of the cost
(`Mission.envelope`): where the cost jumps, it takes the lower side. The limit of the bounds is the optimum of that
problem, which may be below the real one. The hypotheses on the cells are in `Tight`.

## Not here yet

- Costs in the classical models, and a limit on the number of vehicles there.
- The solver: that its number is a lower bound of the relaxation is a hypothesis of `Bodies.validity`. The running maximum
  of the bounds it reports, the reductions and the clipping of the paper are not here.
- That the time of flight of `TimeOfFlight` is the duration of the actual arc, which the paper cites from the
  literature. So `transferCost` is the cost given by the formula.
- The numbers themselves. The steps of `Certificate` take the enclosures of the cost and of its two rates as hypotheses;
  the program computes them with ball arithmetic (Arb), which is trusted, not verified here. The series form it uses
  near the parabola is not here either. `Lambert.unknown_mem` encloses the root, but `Certificate` does not use it: the
  enclosures are assumed whole.
- Units. The gravitational parameter is 1 here; the program normalizes each pair of bodies and reports km/s and days.
  `Lambert.transferCost_scale` gives the change of units and is not connected to `Certificate`.

## Sources and related work

- MTZ constraints: C. E. Miller, A. W. Tucker, R. A. Zemlin, *Journal of the ACM* 7(4), 1960,
  [doi:10.1145/321043.321046](https://doi.org/10.1145/321043.321046).
- Load variables: usually credited to R. V. Kulkarni and P. R. Bhave, 1985,
  [doi:10.1016/0377-2217(85)90284-X](https://doi.org/10.1016/0377-2217(85)90284-X), as corrected by I. Kara, G. Laporte
  and T. Bektaş, [doi:10.1016/S0377-2217(03)00377-1](https://doi.org/10.1016/S0377-2217(03)00377-1). The attribution
  comes from later papers and is still to be checked in the originals.
- Big-M time constraints: M. Desrochers, J. K. Lenstra, M. W. P. Savelsbergh, F. Soumis, 1988,
  [CWI](https://ir.cwi.nl/pub/2036/2036D.pdf).

Routing in Lean elsewhere:

- [formal-papers](https://github.com/google-deepmind/formal-papers) proves that the MTZ constraints describe single tours
  and compares them with the Dantzig-Fulkerson-Johnson constraints (`SubtourElimination`).
- [sequence-routing-formulations](https://github.com/bernalde/sequence-routing-formulations) decodes a position model to
  routes and proves that a timing is feasible exactly when the earliest schedule meets the windows, the same fact as
  `VRP.exists_serves_iff`.

Lambert's problem in Lean elsewhere:

- [leanexe](https://github.com/exaspec/leanexe) (J. Stephens, `Demos/Orbit`, November 2026) came first with the argument of
  `TimeOfFlight`: the time of flight as an integral in the angle parameter, its strict decrease on the two sides of 0, and
  the single root. The version here was written before finding it. It also proves what is only cited here: that the
  formula gives the motion under Newton's equation, when the two positions and the center are not on one line
  (`lambert_newton`).
- On paper, uniqueness for zero revolutions is in C. Simó, *Collectanea Mathematica* 24, 1973, and in A. Albouy and
  A. J. Ureña, 2020, [doi:10.1140/epjst/e2020-900198-x](https://doi.org/10.1140/epjst/e2020-900198-x), Theorem 7.2 of the
  [preprint](https://arxiv.org/abs/2001.09301).

## Check it

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get $(grep -ho '^import Mathlib[.A-Za-z0-9]*' VrpLean/*.lean VrpLeanTest.lean | cut -c8- | sort -u)
lake build
lake test
```

Naming the modules the files import downloads a small part of Mathlib instead of all of it. `lake test` runs small instances against the
definitions and fails if a theorem uses an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

Lean checks the proofs. Whether the definitions in `VrpLean/` say what they should is
for a reader to judge.

## AI use

The definitions and demonstrations were produced with the support of an AI assistant (Claude) and validated by Guilherme Zeni.

## Cite

DOI [10.5281/zenodo.25802674](https://doi.org/10.5281/zenodo.25802674) always leads to the latest version. Each release also has its own
DOI on Zenodo; a paper that relies on a result should cite that one. `CITATION.cff` has the other fields.

## License

[Apache License 2.0](LICENSE), the license of Mathlib.
