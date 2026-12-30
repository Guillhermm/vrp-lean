import VrpLean.CellNetwork

/-!
# The interplanetary problem and its cell relaxation

`Mission` is the interplanetary routing problem in continuous time and `CellRelaxation` its relaxation on time cells.
The transfer cost is an arbitrary function: nothing here depends on orbital mechanics.
-/

namespace VRP

variable {V C K R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The data of the problem. The depot is `none`. `admissible i j t d` says that the transfer from `i` to `j` that
leaves at `t` and lasts `d` has a defined cost within the threshold, and `cost i j t d` is that cost. -/
structure Mission (V K R : Type*) where
  admissible : Option V → Option V → R → R → Prop
  cost : Option V → Option V → R → R → R
  demand : V → R
  capacity : K → R
  budget : K → WithTop R
  ready : V → R
  due : V → R
  stayMin : V → R
  stayMax : V → WithTop R
  horizon : R
  durationMin : R
  durationMax : R

namespace Mission

/-- A transfer from `i` at time `t` to `j` at time `t'` is allowed. -/
structure Leg (P : Mission V K R) (i j : Option V) (t t' : R) : Prop where
  start_nonneg : 0 ≤ t
  le_horizon : t' ≤ P.horizon
  durationMin_le : P.durationMin ≤ t' - t
  le_durationMax : t' - t ≤ P.durationMax
  admissible : P.admissible i j t (t' - t)

/-- Arriving at target `j` at `θ` and leaving at `σ` is allowed. -/
structure Stay (P : Mission V K R) (j : V) (θ σ : R) : Prop where
  arrival_nonneg : 0 ≤ θ
  le_horizon : θ ≤ P.horizon
  ready_le : P.ready j ≤ θ
  le_due : θ ≤ P.due j
  stayMin_le : θ + P.stayMin j ≤ σ
  le_stayMax : ((σ - θ : R) : WithTop R) ≤ P.stayMax j

/-- From body `i` at time `t`, the stops `(target, arrival, departure)` in order and the arrival at the depot at `e`
are all allowed. -/
def ValidFrom (P : Mission V K R) (i : Option V) (t : R) : List (V × R × R) → R → Prop
  | [], e => P.Leg i none t e
  | (v, θ, σ) :: p, e => P.Leg i (some v) t θ ∧ P.Stay v θ σ ∧ P.ValidFrom (some v) σ p e

/-- The sum of the transfer costs of the same trip. -/
def costFrom (P : Mission V K R) (i : Option V) (t : R) : List (V × R × R) → R → R
  | [], e => P.cost i none t (e - t)
  | (v, θ, σ) :: p, e => P.cost i (some v) t (θ - t) + P.costFrom (some v) σ p e

/-- The transfer cost of a craft, zero if it stays at the depot. -/
def tripCost (P : Mission V K R) (t : R) (p : List (V × R × R)) (e : R) : R :=
  match p with
  | [] => 0
  | s :: p => P.costFrom none t (s :: p) e

/-- One trip per craft, possibly empty, that together visit every target exactly once, within
capacity and budget. -/
structure Solution (P : Mission V K R) where
  launch : K → R
  stops : K → List (V × R × R)
  finish : K → R
  valid : ∀ k, stops k ≠ [] → P.ValidFrom none (launch k) (stops k) (finish k)
  nodup : ∀ k, ((stops k).map Prod.fst).Nodup
  assigned : ∀ j, ∃! k, j ∈ (stops k).map Prod.fst
  capacity : ∀ k, (((stops k).map Prod.fst).map P.demand).sum ≤ P.capacity k
  budget : ∀ k, (P.tripCost (launch k) (stops k) (finish k) : WithTop R) ≤ P.budget k

/-- The objective. -/
def Solution.cost [Fintype K] {P : Mission V K R} (S : P.Solution) : R :=
  ∑ k, P.tripCost (S.launch k) (S.stops k) (S.finish k)

end Mission

/-- Time cells `[lower c, upper c]` that cover the horizon, the transfer pairs kept in the network, and their costs. -/
structure Cells (C : Type*) (P : Mission V K R) where
  lower : C → R
  upper : C → R
  cover : ∀ t, 0 ≤ t → t ≤ P.horizon → ∃ c, lower c ≤ t ∧ t ≤ upper c
  kept : Option V → C → Option V → C → Prop
  price : Option V → C → Option V → C → R
  /-- A pair is dropped only if no allowed transfer uses it. -/
  safe_drop : ∀ i c j c' t t', i ≠ j → lower c ≤ t → t ≤ upper c → lower c' ≤ t' → t' ≤ upper c' →
    P.Leg i j t t' → kept i c j c'
  /-- The price of a pair is at most the cost of any allowed transfer that uses it. -/
  price_le : ∀ i c j c' t t', kept i c j c' → lower c ≤ t → t ≤ upper c → lower c' ≤ t' → t' ≤ upper c' →
    P.Leg i j t t' → price i c j c' ≤ P.cost i j t (t' - t)

/-- The feasible points of the relaxation: rows (R1) to (R8), and no pair outside the network. -/
structure CellRelaxation [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} (N : Cells C P)
    (z : K → Option V → C → Option V → C → R) (w : K → V → C → C → R) (u : K → V → R) : Prop
    extends CellFlow z w u where
  kept : ∀ k i c j c', z k i c j c' = 1 → N.kept i c j c'
  stay : ∀ k j c c', w k j c c' = 1 →
    ∃ θ σ, N.lower c ≤ θ ∧ θ ≤ N.upper c ∧ N.lower c' ≤ σ ∧ σ ≤ N.upper c' ∧ P.Stay j θ σ
  /-- (R6) -/
  capacity : ∀ k, ∑ j, P.demand j * ∑ c', ∑ i, ∑ c, z k i c (some j) c' ≤ P.capacity k
  /-- (R7) -/
  budget : ∀ k, ((∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' : R) : WithTop R) ≤ P.budget k
  one_le : ∀ k i, 1 ≤ u k i
  le_card : ∀ k i, u k i ≤ Fintype.card V

end VRP
