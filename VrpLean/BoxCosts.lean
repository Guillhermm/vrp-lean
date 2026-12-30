import VrpLean.Validity

/-!
# Cells from box costs

The interplanetary paper states its hypotheses over boxes of (departure time, duration), for a cost that is infinite
where the transfer is undefined. `Cells.ofBoxes` turns those hypotheses into the ones `Cells` asks for.
-/

namespace VRP

variable {V C K R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The mission `P` with transfer cost `δ`, infinite where undefined, and transfers up to the threshold `limit`. -/
def Mission.withCost (P : Mission V K R) (δ : Option V → Option V → R → R → WithTop R) (limit : WithTop R) :
    Mission V K R :=
  { P with
    admissible := fun i j t d => δ i j t d ≠ ⊤ ∧ δ i j t d ≤ limit
    cost := fun i j t d => (δ i j t d).untopD 0 }

/-- The departure times `t` and durations `d` that a transfer may have. -/
structure Mission.Domain (P : Mission V K R) (t d : R) : Prop where
  start_nonneg : 0 ≤ t
  le_horizon : t + d ≤ P.horizon
  durationMin_le : P.durationMin ≤ d
  le_durationMax : d ≤ P.durationMax

/-- The points of the domain that depart in cell `c` and arrive in cell `c'`. -/
def Mission.Box (P : Mission V K R) (lower upper : C → R) (c c' : C) (t d : R) : Prop :=
  (lower c ≤ t ∧ t ≤ upper c) ∧ (lower c' ≤ t + d ∧ t + d ≤ upper c') ∧ P.Domain t d

omit [IsStrictOrderedRing R] in
theorem Mission.Leg.box {P : Mission V K R} {δ : Option V → Option V → R → R → WithTop R} {limit : WithTop R}
    {i j : Option V} {t t' : R} (h : (P.withCost δ limit).Leg i j t t') {lower upper : C → R} {c c' : C}
    (h1 : lower c ≤ t) (h2 : t ≤ upper c) (h3 : lower c' ≤ t') (h4 : t' ≤ upper c') :
    P.Box lower upper c c' t (t' - t) := by
  refine ⟨⟨h1, h2⟩, ?_, ⟨h.start_nonneg, ?_, h.durationMin_le, h.le_durationMax⟩⟩
  · rw [add_sub_cancel]
    exact ⟨h3, h4⟩
  · rw [add_sub_cancel]
    exact h.le_horizon

/-- `price_le` is (V1): a price is at most the cost everywhere in its box. `safe_drop` is (V2): a pair is dropped only
if no point of its box has a defined cost within the threshold. -/
def Cells.ofBoxes (P : Mission V K R) (δ : Option V → Option V → R → R → WithTop R) (limit : WithTop R)
    (lower upper : C → R) (cover : ∀ t, 0 ≤ t → t ≤ P.horizon → ∃ c, lower c ≤ t ∧ t ≤ upper c)
    (kept : Option V → C → Option V → C → Prop) (price : Option V → C → Option V → C → R)
    (price_le : ∀ i c j c', kept i c j c' → ∀ t d, P.Box lower upper c c' t d → (price i c j c' : WithTop R) ≤ δ i j t d)
    (safe_drop : ∀ i c j c', i ≠ j → ¬ kept i c j c' → ∀ t d, P.Box lower upper c c' t d →
      ¬ (δ i j t d ≠ ⊤ ∧ δ i j t d ≤ limit)) : Cells C (P.withCost δ limit) where
  lower := lower
  upper := upper
  cover := cover
  kept := kept
  price := price
  safe_drop i c j c' t t' hij h1 h2 h3 h4 h := by
    by_contra hk
    exact safe_drop i c j c' hij hk _ _ (h.box h1 h2 h3 h4) h.admissible
  price_le i c j c' t t' hk h1 h2 h3 h4 h := by
    have hp := price_le i c j c' hk _ _ (h.box h1 h2 h3 h4)
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 h.admissible.1
    have hc : (P.withCost δ limit).cost i j t (t' - t) = x := by simp [Mission.withCost, ← hx]
    rw [hc]
    rw [← hx] at hp
    exact WithTop.coe_le_coe.1 hp

end VRP
