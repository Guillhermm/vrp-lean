import VrpLean.CostRate
import VrpLean.Orbital

/-!
# Certified prices

`Bodies.Certified i j Ω L` says that `L` was obtained as a lower bound over the set `Ω` of (departure, duration) by the
steps of the certified procedure of the interplanetary paper: the Hohmann floor, a direct enclosure of the cost, a
mean-value form in angles or in dates, and splitting. Every such number is a lower bound (`Certified.le`), in whatever
order the steps were taken, and prices obtained this way give valid cells (`Bodies.cells`).

The enclosures computed by the program enter as hypotheses of each step: this file proves that they suffice.
-/

open Real Set

namespace VRP

variable {V K C : Type*}

namespace Bodies

variable (B : Bodies V)

/-- The angle without the reduction to one turn. -/
def lifted (i j : Option V) (t d : ℝ) : ℝ := B.longitude j - B.longitude i + B.motion j * (t + d) - B.motion i * t

theorem angle_eq_of_mem {i j : Option V} {t d : ℝ} {k : ℤ} (h : B.lifted i j t d - 2 * π * k ∈ Ico 0 (2 * π)) :
    B.angle i j t d = B.lifted i j t d - 2 * π * k := by
  have hπ : 0 < 2 * π := by positivity
  have : ⌊B.lifted i j t d / (2 * π)⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
    constructor <;> nlinarith [h.1, h.2]
  rw [angle, ← lifted, Int.fract, this]
  field_simp

/-- The rate of the cost in the departure time. -/
noncomputable def rateStart (i j : Option V) (p : ℝ × ℝ) : ℝ :=
  (B.motion j - B.motion i) * Lambert.rateAngle (B.radius i) (B.radius j) (B.angle i j p.1 p.2) p.2

/-- The rate of the cost in the duration, for a fixed departure. -/
noncomputable def rateLength (i j : Option V) (p : ℝ × ℝ) : ℝ :=
  B.motion j * Lambert.rateAngle (B.radius i) (B.radius j) (B.angle i j p.1 p.2) p.2 +
    Lambert.rateDuration (B.radius i) (B.radius j) (B.angle i j p.1 p.2) p.2

/-- The cost as a real number, at a pair (departure, duration). -/
noncomputable def value (i j : Option V) (p : ℝ × ℝ) : ℝ :=
  Lambert.transferCost (B.radius i) (B.radius j) (B.angle i j p.1 p.2) p.2

/-- The mean value theorem in dates, on a box whose angle stays in one turn. -/
theorem exists_rates {i j : Option V} (hij : i ≠ j) {k : ℤ} {t₀ t₁ d₀ d₁ : ℝ} (hd : 0 < d₀)
    (hk : ∀ p ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁, B.lifted i j p.1 p.2 - 2 * π * k ∈ Ico 0 (2 * π)) {p q : ℝ × ℝ}
    (hp : p ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁) (hq : q ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁) : ∃ a ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁,
      B.value i j q - B.value i j p = (q.1 - p.1) * B.rateStart i j a + (q.2 - p.2) * B.rateLength i j a := by
  have mem : ∀ z ∈ Icc (0 : ℝ) 1, (p.1 + z * (q.1 - p.1), p.2 + z * (q.2 - p.2)) ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁ := fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
    have hz' : 0 ≤ 1 - z := by linarith [hz.2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only
    · linarith [mul_le_mul_of_nonneg_left a1 hz', mul_le_mul_of_nonneg_left b1 hz.1]
    · linarith [mul_le_mul_of_nonneg_left a2 hz', mul_le_mul_of_nonneg_left b2 hz.1]
    · linarith [mul_le_mul_of_nonneg_left a3 hz', mul_le_mul_of_nonneg_left b3 hz.1]
    · linarith [mul_le_mul_of_nonneg_left a4 hz', mul_le_mul_of_nonneg_left b4 hz.1]
  have line : ∀ u v z : ℝ, HasDerivAt (fun z => u + z * (v - u)) (v - u) z := fun u v z => by
    simpa using ((hasDerivAt_id z).mul_const (v - u)).const_add u
  have D : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt (fun z => Lambert.transferCost (B.radius i) (B.radius j)
      (B.lifted i j (p.1 + z * (q.1 - p.1)) (p.2 + z * (q.2 - p.2)) - 2 * π * k) (p.2 + z * (q.2 - p.2))) _ z :=
    fun z hz => by
      have hm := hk _ (mem z hz)
      have hP : HasDerivAt
          (fun z => B.lifted i j (p.1 + z * (q.1 - p.1)) (p.2 + z * (q.2 - p.2)) - 2 * π * k)
          (B.motion j * ((q.1 - p.1) + (q.2 - p.2)) - B.motion i * (q.1 - p.1)) z :=
        ((((line p.1 q.1 z).fun_add (line p.2 q.2 z)).const_mul (B.motion j)).const_add
          (B.longitude j - B.longitude i)).fun_sub ((line p.1 q.1 z).const_mul (B.motion i)) |>.sub_const _
      exact Lambert.hasDerivAt_transferCost (B.radius_pos i) (B.radius_pos j) (B.radius_ne i j hij) hP
        (line p.2 q.2 z) ⟨hm.1, hm.2.le⟩ (hd.trans_le (mem z hz).2.1)
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun z hz => (D z hz).continuousAt.continuousWithinAt) fun z hz => D z (Ioo_subset_Icc_self hz)
  have hz' := Ioo_subset_Icc_self hz
  refine ⟨_, mem z hz', ?_⟩
  simp only [value, rateStart, rateLength]
  rw [B.angle_eq_of_mem (hk _ (mem z hz')), B.angle_eq_of_mem (hk _ hp), B.angle_eq_of_mem (hk _ hq)]
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel, sub_zero, div_one] at e
  rw [← e]
  ring

/-- The steps that produce a lower bound of the cost over a set of pairs (departure, duration). The predicate says that
each step is sound, not that a computation ran: it holds exactly for the lower bounds (`certified_iff`). -/
inductive Certified (i j : Option V) : Set (ℝ × ℝ) → ℝ → Prop
  /-- The Hohmann floor. -/
  | floor {Ω : Set (ℝ × ℝ)} {L : ℝ} (hL : L ≤ Lambert.hohmannCost (B.radius i) (B.radius j)) : Certified i j Ω L
  /-- An enclosure of the cost over a hull of angles and durations. -/
  | enclosure {Ω : Set (ℝ × ℝ)} {L : ℝ} (hull : Set (ℝ × ℝ)) (hΩ : ∀ p ∈ Ω, (B.angle i j p.1 p.2, p.2) ∈ hull)
      (hL : ∀ a ∈ hull, L ≤ Lambert.transferCost (B.radius i) (B.radius j) a.1 a.2) : Certified i j Ω L
  /-- A lower bound `v` at one point of a hull of angles and durations, and enclosures of the two rates over it. -/
  | angles {Ω : Set (ℝ × ℝ)} {L φ₀ φ₁ d₀ d₁ v : ℝ} (c : ℝ × ℝ) (U W : Set ℝ) (h0 : 0 ≤ φ₀) (hπ : φ₁ ≤ 2 * π) (hd : 0 < d₀)
      (hΩ : ∀ p ∈ Ω, (B.angle i j p.1 p.2, p.2) ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁) (hc : c ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁)
      (hU : ∀ a ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁, Lambert.rateAngle (B.radius i) (B.radius j) a.1 a.2 ∈ U)
      (hW : ∀ a ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁, Lambert.rateDuration (B.radius i) (B.radius j) a.1 a.2 ∈ W)
      (hv : v ≤ Lambert.transferCost (B.radius i) (B.radius j) c.1 c.2)
      (hL : ∀ a ∈ Icc φ₀ φ₁ ×ˢ Icc d₀ d₁, ∀ g ∈ U, ∀ h ∈ W, L ≤ v + (a.1 - c.1) * g + (a.2 - c.2) * h) :
      Certified i j Ω L
  /-- The same in dates, when the angle stays in one turn over the box. -/
  | dates {Ω : Set (ℝ × ℝ)} {L t₀ t₁ d₀ d₁ v : ℝ} (k : ℤ) (c : ℝ × ℝ) (U W : Set ℝ) (hd : 0 < d₀)
      (hk : ∀ p ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁, B.lifted i j p.1 p.2 - 2 * π * k ∈ Ico 0 (2 * π))
      (hΩ : Ω ⊆ Icc t₀ t₁ ×ˢ Icc d₀ d₁) (hc : c ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁)
      (hU : ∀ a ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁, B.rateStart i j a ∈ U)
      (hW : ∀ a ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁, B.rateLength i j a ∈ W) (hv : v ≤ B.value i j c)
      (hL : ∀ a ∈ Icc t₀ t₁ ×ˢ Icc d₀ d₁, ∀ g ∈ U, ∀ h ∈ W, L ≤ v + (a.1 - c.1) * g + (a.2 - c.2) * h) :
      Certified i j Ω L
  /-- Pieces that cover the set, each with a bound at least `L`. Pieces outside the set need not be listed. -/
  | split {Ω : Set (ℝ × ℝ)} {L : ℝ} (n : ℕ) (piece : Fin n → Set (ℝ × ℝ)) (bound : Fin n → ℝ)
      (cover : ∀ p ∈ Ω, ∃ m, p ∈ piece m) (hb : ∀ m, Certified i j (piece m) (bound m)) (hL : ∀ m, L ≤ bound m) :
      Certified i j Ω L

variable {B}

/-- Theorem "Validity of the certified box bound": a certified number is at most the cost at every point. -/
theorem Certified.le {i j : Option V} (hij : i ≠ j) {Ω : Set (ℝ × ℝ)} {L : ℝ} (h : B.Certified i j Ω L) :
    ∀ p ∈ Ω, L ≤ B.value i j p := by
  induction h with
  | floor hL =>
    intro p _
    rw [value]
    exact hL.trans (Lambert.hohmann_le_transferCost (B.radius_pos i) (B.radius_pos j) (B.radius_ne i j hij)
      ⟨(B.angle_mem i j p.1 p.2).1, (B.angle_mem i j p.1 p.2).2.le⟩)
  | enclosure hull hΩ hL =>
    intro p hp
    have := hL (B.angle i j p.1 p.2, p.2) (hΩ p hp)
    rw [value]
    exact this
  | angles c U W h0 hπ hd hΩ hc hU hW hv hL =>
    intro p hp
    obtain ⟨a, ha, e⟩ := Lambert.exists_rates (B.radius_pos i) (B.radius_pos j) (B.radius_ne i j hij) h0 hπ hd hc (hΩ p hp)
    have := hL (B.angle i j p.1 p.2, p.2) (hΩ p hp) _ (hU a ha) _ (hW a ha)
    dsimp only at this e
    rw [value]
    linarith
  | dates k c U W hd hk hΩ hc hU hW hv hL =>
    intro p hp
    obtain ⟨a, ha, e⟩ := B.exists_rates hij hd hk hc (hΩ hp)
    have := hL p (hΩ hp) _ (hU a ha) _ (hW a ha)
    linarith
  | split n piece bound cover _ hL ih =>
    intro p hp
    obtain ⟨m, hm⟩ := cover p hp
    exact (hL m).trans (ih m p hm)

variable (B)

/-- Cells with certified prices. A pair is dropped only if its box is empty or a certified number exceeds the
threshold. The cost `δ` may be either convention, or any other cost that is nowhere below the formula. -/
noncomputable def cells (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ) (limit : WithTop ℝ)
    (hδ : ∀ i j, i ≠ j → ∀ t d, P.Domain t d → B.cost i j t d ≤ δ i j t d) (lower upper : C → ℝ)
    (cover : ∀ t, 0 ≤ t → t ≤ P.horizon → ∃ c, lower c ≤ t ∧ t ≤ upper c)
    (kept : Option V → C → Option V → C → Prop) (price : Option V → C → Option V → C → ℝ)
    (no_loop : ∀ i c j c', kept i c j c' → i ≠ j)
    (certified : ∀ i c j c', kept i c j c' →
      B.Certified i j {p | P.Box lower upper c c' p.1 p.2} (price i c j c'))
    (dropped : ∀ i c j c', i ≠ j → ¬ kept i c j c' → (∀ t d, ¬ P.Box lower upper c c' t d) ∨
      ∃ L : ℝ, limit < L ∧ B.Certified i j {p | P.Box lower upper c c' p.1 p.2} L) :
    Cells C (P.withCost δ limit) :=
  Cells.ofBoxes P δ limit lower upper cover kept price
    (fun i c j c' h t d hb => (WithTop.coe_le_coe.2 ((certified i c j c' h).le (no_loop i c j c' h) (t, d) hb)).trans
      (hδ i j (no_loop i c j c' h) t d hb.2.2))
    (fun i c j c' hij h t d hb hle => by
      rcases dropped i c j c' hij h with h | ⟨L, h1, h2⟩
      · exact h t d hb
      · exact ((h1.trans_le (WithTop.coe_le_coe.2 (h2.le hij (t, d) hb))).trans_le (hδ i j hij t d hb.2.2)).not_ge hle.2)

end Bodies

end VRP
