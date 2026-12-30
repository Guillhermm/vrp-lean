import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Feasible solutions of the capacitated vehicle routing problem

A route is the list of customers a vehicle visits, in order; the depot at both ends is implicit.
There is no cost yet, and the number of vehicles is not limited.
-/

namespace VRP

/-- Demands of the customers in `V`, which leaves the depot out, and the capacity shared by all vehicles.
The signs of the demands are not restricted; a theorem that needs `0 ≤ demand i` asks for it. -/
structure Instance (V R : Type*) where
  demand : V → R
  capacity : R

variable {V R : Type*}

/-- `routes` visits every customer exactly once and respects the capacity on each route. -/
structure Instance.Feasible [AddCommMonoid R] [LE R] (I : Instance V R)
    (routes : List (List V)) : Prop where
  nonempty : ∀ r ∈ routes, r ≠ []
  nodup : routes.flatten.Nodup
  covers : ∀ i, i ∈ routes.flatten
  capacity : ∀ r ∈ routes, (r.map I.demand).sum ≤ I.capacity

/-- Some route goes from customer `i` straight to customer `j`. -/
def Follows (routes : List (List V)) (i j : V) : Prop :=
  ∃ r ∈ routes, [i, j] <:+: r

end VRP
