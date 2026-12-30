import VrpLean.Convergence

/-!
# What the convergence theorem assumes and where it leads

Its hypotheses can be met for any nonnegative cost (`exists_tight`), so it is not empty. Its limit is at most the
optimum of the original problem (`Mission.optimum_envelope_le`), and equal to it if the cost is lower semicontinuous
(`tendsto_optimum_of_lowerSemicontinuous`).
-/

namespace VRP

open Filter Topology

variable {V C K : Type*}

/-- The infimum of a nonnegative cost over a box is at most the cost everywhere in it. -/
theorem Mission.sInf_box_le {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ}
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {lower upper : C → ℝ} {i j : Option V} {c c' : C} {t d : ℝ}
    (hb : P.Box lower upper c c' t d) :
    ((sInf {y : ℝ | ∃ t d, P.Box lower upper c c' t d ∧ δ i j t d = y} : ℝ) : WithTop ℝ) ≤ δ i j t d := by
  cases hy : δ i j t d with
  | top => exact le_top
  | coe y =>
    refine WithTop.coe_le_coe.2 (csInf_le ⟨0, ?_⟩ ⟨t, d, hb, hy⟩)
    rintro z ⟨a, b, hb', hz⟩
    have := hδ i j a b hb'.2.2
    rw [hz] at this
    exact_mod_cast this

section Exact

variable (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ) (limit : WithTop ℝ)

/-- Cells whose pairs follow the keep rule (K) and cost exactly the infimum of their box. -/
noncomputable def Cells.exact (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) (lower upper : C → ℝ)
    (cover : ∀ t, 0 ≤ t → t ≤ P.horizon → ∃ c, lower c ≤ t ∧ t ≤ upper c) : Cells C (P.withCost δ limit) :=
  Cells.ofBoxes P δ limit lower upper cover (fun i c j c' => InfLe (P.Box lower upper c c') (δ i j) limit)
    (fun i c j c' => sInf {y : ℝ | ∃ t d, P.Box lower upper c c' t d ∧ δ i j t d = y})
    (fun _ _ _ _ _ _ _ hb => Mission.sInf_box_le hδ hb)
    (fun i c j c' _ hk t d hb h => hk fun ε hε =>
      ⟨t, d, hb, h.1, h.2.trans (le_add_of_nonneg_right (by exact_mod_cast hε.le))⟩)

variable {P δ limit}

theorem Cells.exact_tight (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {lower upper : C → ℝ}
    (cover : ∀ t, 0 ≤ t → t ≤ P.horizon → ∃ c, lower c ≤ t ∧ t ≤ upper c) {h : ℝ} (hw : ∀ c, upper c - lower c ≤ h) :
    Tight (Cells.exact P δ limit hδ lower upper cover) h 0 where
  width_le := hw
  price_le _ _ _ _ _ _ _ _ hb := Mission.sInf_box_le hδ hb
  kept_iff _ _ _ _ _ := Iff.rfl
  le_price i c j c' _ hk ε hε := by
    obtain ⟨t, d, hb, ht, _⟩ := hk 1 one_pos
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 ht
    obtain ⟨z, ⟨a, b, hb', hz⟩, hlt⟩ := exists_lt_of_csInf_lt
      (s := {y : ℝ | ∃ t d, P.Box lower upper c c' t d ∧ δ i j t d = y}) ⟨y, t, d, hb, hy.symm⟩
      (lt_add_of_pos_right _ hε)
    refine ⟨a, b, hb', hz ▸ WithTop.coe_ne_top, ?_⟩
    rw [hz, ← WithTop.coe_add, add_zero]
    exact WithTop.coe_le_coe.2 hlt.le

theorem uniform_cover {T : ℝ} (q : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ T) :
    ∃ c : Fin (q + 1), (c : ℝ) * (T / (q + 1)) ≤ t ∧ t ≤ ((c : ℝ) + 1) * (T / (q + 1)) := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  rcases (h0.trans h1).eq_or_lt with rfl | hT
  · exact ⟨0, by simpa using h0, by simpa using h1⟩
  have hw : 0 < T / (q + 1) := by positivity
  have hf := Nat.floor_le (div_nonneg h0 hw.le)
  have hf' := Nat.lt_floor_add_one (t / (T / (q + 1)))
  rw [le_div_iff₀ hw] at hf
  rw [div_lt_iff₀ hw] at hf'
  by_cases hc : ⌊t / (T / (q + 1))⌋₊ < q + 1
  · exact ⟨⟨_, hc⟩, hf, hf'.le⟩
  · refine ⟨Fin.last q, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hw.le) hf
      simp only [Fin.val_last]
      exact_mod_cast (Nat.le_succ q).trans (not_lt.1 hc)
    · simp only [Fin.val_last]
      rwa [mul_div_cancel₀ _ hq.ne']

/-- For any nonnegative cost, uniform cells with exact prices meet the hypotheses of `tendsto_optimum`. -/
theorem exists_tight (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ) (limit : WithTop ℝ)
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) :
    ∃ (N : ∀ q : ℕ, Cells (Fin (q + 1)) (P.withCost δ limit)) (h : ℕ → ℝ), (∀ q, Tight (N q) (h q) 0) ∧
      Tendsto h atTop (𝓝 0) := by
  refine ⟨fun q => Cells.exact P δ limit hδ (fun c => (c : ℝ) * (P.horizon / (q + 1)))
    (fun c => ((c : ℝ) + 1) * (P.horizon / (q + 1))) (uniform_cover q), fun q => P.horizon / (q + 1),
    fun q => Cells.exact_tight hδ _ fun c => by linarith, ?_⟩
  simpa [div_eq_mul_inv] using tendsto_one_div_succ.const_mul P.horizon

end Exact

section Compare

variable {P : Mission V K ℝ} {δ δ' : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}

theorem Mission.Leg.of_le (hle : ∀ i j t d, P.Domain t d → δ' i j t d ≤ δ i j t d) {i j : Option V} {t t' : ℝ}
    (h : (P.withCost δ limit).Leg i j t t') : (P.withCost δ' limit).Leg i j t t' ∧
      (P.withCost δ' limit).cost i j t (t' - t) ≤ (P.withCost δ limit).cost i j t (t' - t) := by
  have hd : P.Domain t (t' - t) := ⟨h.1, by rw [add_sub_cancel]; exact h.2, h.3, h.4⟩
  have h1 := hle i j _ _ hd
  obtain ⟨h2, h3⟩ := h.admissible
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 h2
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top h2 h1)
  refine ⟨⟨h.1, h.2, h.3, h.4, ne_top_of_le_ne_top h2 h1, h1.trans h3⟩, ?_⟩
  rw [← hx, ← hy] at h1
  simpa [Mission.withCost, ← hx, ← hy] using WithTop.coe_le_coe.1 h1

theorem Mission.ValidFrom.of_le (hle : ∀ i j t d, P.Domain t d → δ' i j t d ≤ δ i j t d) (p : List (V × ℝ × ℝ))
    (e : ℝ) : ∀ i t, (P.withCost δ limit).ValidFrom i t p e → (P.withCost δ' limit).ValidFrom i t p e ∧
      (P.withCost δ' limit).costFrom i t p e ≤ (P.withCost δ limit).costFrom i t p e := by
  induction p with
  | nil => exact fun i t h => Mission.Leg.of_le hle h
  | cons s p ih =>
    intro i t h
    have h1 := Mission.Leg.of_le hle h.1
    have h2 := ih _ _ h.2.2
    exact ⟨⟨h1.1, ⟨h.2.1.1, h.2.1.2, h.2.1.3, h.2.1.4, h.2.1.5, h.2.1.6⟩, h2.1⟩, add_le_add h1.2 h2.2⟩

/-- A smaller cost has a smaller optimum. -/
theorem Mission.optimum_mono [Fintype K] (hle : ∀ i j t d, P.Domain t d → δ' i j t d ≤ δ i j t d) :
    (P.withCost δ' limit).optimum ≤ (P.withCost δ limit).optimum := by
  refine le_iInf fun S => ?_
  have trip (k : K) : (P.withCost δ' limit).tripCost (S.launch k) (S.stops k) (S.finish k) ≤
      (P.withCost δ limit).tripCost (S.launch k) (S.stops k) (S.finish k) := by
    have hv := S.valid k
    cases hs : S.stops k with
    | nil => exact le_rfl
    | cons s p =>
      rw [hs] at hv
      exact (Mission.ValidFrom.of_le hle _ _ _ _ (hv (by simp))).2
  exact iInf_le_of_le ⟨S.launch, S.stops, S.finish, fun k hk => (Mission.ValidFrom.of_le hle _ _ _ _ (S.valid k hk)).1,
    S.nodup, S.assigned, S.capacity, fun k => (WithTop.coe_le_coe.2 (trip k)).trans (S.budget k)⟩
    (EReal.coe_le_coe_iff.2 (Finset.sum_le_sum fun k _ => trip k))

/-- A number below the cost everywhere is below the regularized cost. -/
theorem Mission.le_envelope_of_forall_le {i j : Option V} {x t d : ℝ}
    (h : ∀ t d, P.Domain t d → (x : WithTop ℝ) ≤ δ i j t d) : (x : WithTop ℝ) ≤ P.envelope δ i j t d := by
  cases hy : P.envelope δ i j t d with
  | top => exact le_top
  | coe y =>
    refine WithTop.coe_le_coe.2 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨t', d', hD, -, -, hle⟩ := Mission.near_of_envelope hy ε hε
    exact WithTop.coe_le_coe.1 ((h t' d' hD).trans hle)

/-- Where the cost is lower semicontinuous on the domain, the envelope changes nothing. -/
theorem Mission.le_envelope {i j : Option V} {t d : ℝ} (hl : ∀ y : ℝ, (y : WithTop ℝ) < δ i j t d →
      ∃ ε > 0, ∀ t' d', P.Domain t' d' → |t' - t| < ε → |d' - d| < ε → (y : WithTop ℝ) < δ i j t' d') :
    δ i j t d ≤ P.envelope δ i j t d := by
  cases hx : P.envelope δ i j t d with
  | top => exact le_top
  | coe x =>
    by_contra hlt
    obtain ⟨y, hxy, hy⟩ : ∃ y : ℝ, x < y ∧ (y : WithTop ℝ) < δ i j t d := by
      cases hz : δ i j t d with
      | top => exact ⟨x + 1, by linarith, WithTop.coe_lt_top _⟩
      | coe z =>
        rw [hz] at hlt
        have := WithTop.coe_lt_coe.1 (not_le.1 hlt)
        exact ⟨(x + z) / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩
    obtain ⟨ε, hε, h⟩ := hl y hy
    obtain ⟨a, b, h1, h2, h3, h4⟩ := Mission.near_of_envelope hx (min ε (y - x)) (lt_min hε (by linarith))
    refine (h a b h1 (h2.trans_le (min_le_left _ _)) (h3.trans_le (min_le_left _ _))).not_ge (h4.trans ?_)
    exact WithTop.coe_le_coe.2 (by linarith [min_le_right ε (y - x)])

theorem Mission.optimum_envelope_le [Fintype K] (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) :
    (P.withCost (P.envelope δ) limit).optimum ≤ (P.withCost δ limit).optimum :=
  Mission.optimum_mono fun _ _ _ _ h => Mission.envelope_le_cost hδ h

/-- If the cost is lower semicontinuous on the domain, the bounds converge to the optimum of the mission itself. -/
theorem tendsto_optimum_of_lowerSemicontinuous [Fintype V] [Fintype K] {C : ℕ → Type*} [∀ q, Fintype (C q)]
    {N : ∀ q, Cells (C q) (P.withCost δ limit)} {h ε : ℕ → ℝ} (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin)
    (hs : ∀ j, 0 ≤ P.stayMin j) (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d)
    (hl : ∀ i j t d, P.Domain t d → ∀ y : ℝ, (y : WithTop ℝ) < δ i j t d →
      ∃ ε > 0, ∀ t' d', P.Domain t' d' → |t' - t| < ε → |d' - d| < ε → (y : WithTop ℝ) < δ i j t' d')
    (hN : ∀ q, Tight (N q) (h q) (ε q)) (hh : Tendsto h atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun q => (N q).optimum) atTop (𝓝 (P.withCost δ limit).optimum) := by
  rw [← le_antisymm (Mission.optimum_envelope_le hδ)
    (Mission.optimum_mono fun i j t d h => Mission.le_envelope (hl i j t d h))]
  exact tendsto_optimum hT hd hs hδ hN hh hε

end Compare

end VRP
