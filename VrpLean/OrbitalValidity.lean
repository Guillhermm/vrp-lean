import VrpLean.Certificate
import VrpLean.Convergence

/-!
# Validity for the orbital cost

`Bodies.validity` joins the pieces: prices certified for the cost of the orbital formula, the relaxation they define, and
the problem itself. What comes from outside is in its hypotheses: the certificates, computed with interval arithmetic,
and the number `β`, which a solver reports for the relaxation. That the formula gives the burns of the physical arc is
not needed for the statement, only for its meaning. The paper asks for a positive shortest duration, since the formula
has no meaning at duration zero.
-/

open Real Set

namespace VRP.Bodies

variable {V K C : Type*} (B : Bodies V)

/-- A certified number is exactly a lower bound: the steps add no assumption of their own. -/
theorem certified_iff {i j : Option V} (hij : i ≠ j) {Ω : Set (ℝ × ℝ)} {L : ℝ} :
    B.Certified i j Ω L ↔ ∀ p ∈ Ω, L ≤ B.value i j p := by
  refine ⟨fun h => h.le hij, fun h => ?_⟩
  refine Certified.enclosure {a | L ≤ Lambert.transferCost (B.radius i) (B.radius j) a.1 a.2} (fun p hp => ?_)
    fun a ha => ha
  exact h p hp

/-- The final maximum with the floor. -/
theorem Certified.max_floor {i j : Option V} {Ω : Set (ℝ × ℝ)} {L : ℝ} (h : B.Certified i j Ω L) :
    B.Certified i j Ω (max L (Lambert.hohmannCost (B.radius i) (B.radius j))) := by
  rcases max_choice L (Lambert.hohmannCost (B.radius i) (B.radius j)) with e | e <;> rw [e]
  · exact h
  · exact .floor le_rfl

section

variable [Fintype V] [Fintype C] [Fintype K] (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ)
  (limit : WithTop ℝ) (hδ : ∀ i j, i ≠ j → ∀ t d, P.Domain t d → B.cost i j t d ≤ δ i j t d) (lower upper : C → ℝ)
  (cover : ∀ t, 0 ≤ t → t ≤ P.horizon → ∃ c, lower c ≤ t ∧ t ≤ upper c)
  (kept : Option V → C → Option V → C → Prop) (price : Option V → C → Option V → C → ℝ)
  (no_loop : ∀ i c j c', kept i c j c' → i ≠ j)
  (certified : ∀ i c j c', kept i c j c' → B.Certified i j {p | P.Box lower upper c c' p.1 p.2} (price i c j c'))
  (dropped : ∀ i c j c', i ≠ j → ¬ kept i c j c' → (∀ t d, ¬ P.Box lower upper c c' t d) ∨
    ∃ L : ℝ, limit < L ∧ B.Certified i j {p | P.Box lower upper c c' p.1 p.2} L)

/-- Theorem "Validity" for the orbital cost: with certified prices, a number `β` at most the value of every solution of
the relaxation is at most the optimum of the problem, and if the relaxation has no solution neither has the problem. -/
theorem validity (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin) :
    (∀ β : ℝ, (∀ z w u, CellRelaxation (B.cells P δ limit hδ lower upper cover kept price no_loop certified dropped) z w u →
        β ≤ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', price i c j c' * z k i c j c') → (β : EReal) ≤ (P.withCost δ limit).optimum) ∧
    ((∀ z w u, ¬ CellRelaxation (B.cells P δ limit hδ lower upper cover kept price no_loop certified dropped) z w u) →
      IsEmpty (P.withCost δ limit).Solution) :=
  ⟨fun _ hβ => le_iInf fun S => EReal.coe_le_coe_iff.2 (Mission.bound_le (P := P.withCost δ limit) hT hd _ hβ S),
    fun h => Mission.isEmpty_solution (P := P.withCost δ limit) hT hd _ h⟩

end

end VRP.Bodies
