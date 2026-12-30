import VrpLean.Plans

/-!
# The cell relaxation is valid

Every solution of the mission maps to a solution of the relaxation that costs no more (`Mission.Solution.relax`),
so a lower bound for the relaxation is a lower bound for the mission (`Mission.bound_le`).
-/

namespace VRP

variable {V C K R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The mission `P` with other transfers and costs. -/
def Mission.withTransfers (P : Mission V K R) (admissible : Option V → Option V → R → R → Prop)
    (cost : Option V → Option V → R → R → R) : Mission V K R :=
  { P with admissible := admissible, cost := cost }

/-- Every transfer allowed in `P'` fits some kept pair of `N` that costs no more. The cells may depend on the transfer. -/
def Cells.Carries {P : Mission V K R} (N : Cells C P) (P' : Mission V K R) : Prop :=
  ∀ i j t t', i ≠ j → P'.Leg i j t t' → ∃ c c', (N.lower c ≤ t ∧ t ≤ N.upper c) ∧ (N.lower c' ≤ t' ∧ t' ≤ N.upper c') ∧
    N.kept i c j c' ∧ N.price i c j c' ≤ P'.cost i j t (t' - t)

theorem Cells.carries {P : Mission V K R} (hd : 0 ≤ P.durationMin) (N : Cells C P) : N.Carries P := by
  intro i j t t' hij h
  obtain ⟨c, h1⟩ := N.cover t h.start_nonneg (by linarith [h.durationMin_le, h.le_horizon])
  obtain ⟨c', h2⟩ := N.cover t' (by linarith [h.durationMin_le, h.start_nonneg]) h.le_horizon
  have hk := N.safe_drop i c j c' t t' hij h1.1 h1.2 h2.1 h2.2 h
  exact ⟨c, c', h1, h2, hk, N.price_le i c j c' t t' hk h1.1 h1.2 h2.1 h2.2 h⟩

section Trip

variable {P : Mission V K R} {N : Cells C P} {admissible : Option V → Option V → R → R → Prop}
  {cost : Option V → Option V → R → R → R}

theorem Cells.Carries.exists_stops (hN : N.Carries (P.withTransfers admissible cost)) (p : List (V × R × R)) (e : R) :
    ∀ i t, (P.withTransfers admissible cost).ValidFrom i t p e → (p = [] → i ≠ none) →
      (∀ v, i = some v → v ∉ p.map Prod.fst) → (p.map Prod.fst).Nodup →
      ∃ c q e', (N.lower c ≤ t ∧ t ≤ N.upper c) ∧ q.map Prod.fst = p.map Prod.fst ∧
        (∀ a ∈ legsFrom i c q e', N.kept a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
        (∀ s ∈ q, ∃ θ σ, N.lower s.2.1 ≤ θ ∧ θ ≤ N.upper s.2.1 ∧ N.lower s.2.2 ≤ σ ∧ σ ≤ N.upper s.2.2 ∧
          P.Stay s.1 θ σ) ∧
        ((legsFrom i c q e').map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum ≤
          (P.withTransfers admissible cost).costFrom i t p e := by
  induction p with
  | nil =>
    intro i t h hi _ _
    obtain ⟨c, c', h1, _, h3, h4⟩ := hN _ _ _ _ (hi rfl) h
    exact ⟨c, [], c', h1, rfl, by simpa [legsFrom] using h3, by simp, by simpa [legsFrom, Mission.costFrom] using h4⟩
  | cons s p ih =>
    intro i t h _ hi hn
    obtain ⟨h1, h2, h3⟩ := h
    have hn' := List.nodup_cons.1 hn
    obtain ⟨c, a, hc, ha, hk, hp⟩ := hN _ _ _ _ (fun e => hi _ e (by simp) : i ≠ some s.1) h1
    obtain ⟨b, q, e', hb, hq, hk', hs, hp'⟩ :=
      ih (some s.1) s.2.2 h3 (by simp) (fun v e => by obtain rfl := Option.some.inj e; exact hn'.1) hn'.2
    refine ⟨c, (s.1, a, b) :: q, e', hc, by simp [hq], fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hk
      · exact hk' x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨s.2.1, s.2.2, ha.1, ha.2, hb.1, hb.2, ⟨h2.1, h2.2, h2.3, h2.4, h2.5, h2.6⟩⟩
      · exact hs x hx
    · exact add_le_add hp hp'

/-- A solution with other transfers and costs is a plan, as long as the cells carry its transfers. -/
theorem Mission.Solution.exists_plan [Nonempty C] [Fintype K] (hN : N.Carries (P.withTransfers admissible cost))
    (S : (P.withTransfers admissible cost).Solution) : ∃ Q : CellPlan N, Q.cost ≤ S.cost := by
  have trip (k : K) : ∃ c q e, q.map Prod.fst = (S.stops k).map Prod.fst ∧
      (∀ a ∈ legs c q e, N.kept a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
      (∀ s ∈ q, ∃ θ σ, N.lower s.2.1 ≤ θ ∧ θ ≤ N.upper s.2.1 ∧ N.lower s.2.2 ≤ σ ∧ σ ≤ N.upper s.2.2 ∧
        P.Stay s.1 θ σ) ∧
      ((legs c q e).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum ≤
        (P.withTransfers admissible cost).tripCost (S.launch k) (S.stops k) (S.finish k) := by
    have hv := S.valid k
    have hn := S.nodup k
    cases hs : S.stops k with
    | nil =>
      obtain ⟨c⟩ := ‹Nonempty C›
      exact ⟨c, [], c, by simp [legs, Mission.tripCost]⟩
    | cons s p =>
      rw [hs] at hv hn
      obtain ⟨c, q, e, _, h1, h2⟩ := hN.exists_stops (s :: p) _ none _ (hv (by simp)) (by simp) (by simp) hn
      cases q with
      | nil => simp at h1
      | cons b q => exact ⟨c, b :: q, e, h1, h2⟩
  choose c q e h1 h2 h3 h4 using trip
  refine ⟨⟨c, q, e, fun k => h1 k ▸ S.nodup k, fun j => ?_, fun k => ?_, h2, h3, fun k => ?_⟩, ?_⟩
  · simpa only [h1] using S.assigned j
  · rw [h1]
    exact S.capacity k
  · exact (WithTop.coe_le_coe.2 (h4 k)).trans (S.budget k)
  · exact Finset.sum_le_sum fun k _ => h4 k

end Trip

/-- Every solution of the mission maps to a solution of the relaxation that costs no more. -/
theorem Mission.Solution.relax [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} (hT : 0 ≤ P.horizon)
    (hd : 0 ≤ P.durationMin) (N : Cells C P) (S : P.Solution) :
    ∃ z w u, CellRelaxation N z w u ∧ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' ≤ S.cost := by
  have : Nonempty C := ⟨(N.cover 0 le_rfl hT).choose⟩
  obtain ⟨Q, hQ⟩ := Mission.Solution.exists_plan (P := P) (admissible := P.admissible) (cost := P.cost)
    (N.carries hd) S
  obtain ⟨z, w, u, h, he⟩ := Q.relax
  exact ⟨z, w, u, h, he.trans_le hQ⟩

/-- A lower bound for the relaxation is a lower bound for the mission. -/
theorem Mission.bound_le [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} (hT : 0 ≤ P.horizon)
    (hd : 0 ≤ P.durationMin) (N : Cells C P) {β : R}
    (hβ : ∀ z w u, CellRelaxation N z w u → β ≤ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c')
    (S : P.Solution) : β ≤ S.cost := by
  obtain ⟨z, w, u, h, hle⟩ := S.relax hT hd N
  exact (hβ z w u h).trans hle

/-- If the relaxation has no solution, neither has the mission. -/
theorem Mission.isEmpty_solution [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} (hT : 0 ≤ P.horizon)
    (hd : 0 ≤ P.durationMin) (N : Cells C P) (hN : ∀ z w u, ¬ CellRelaxation N z w u) : IsEmpty P.Solution :=
  ⟨fun S => by obtain ⟨z, w, u, h, _⟩ := S.relax hT hd N; exact hN z w u h⟩

end VRP
