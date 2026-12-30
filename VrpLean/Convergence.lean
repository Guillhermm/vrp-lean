import VrpLean.Limit

/-!
# The bounds converge

As the cells shrink, the optimum of the relaxation tends to that of the problem with the regularized cost
(`tendsto_optimum`), which may be below the optimum of the original problem.
-/

namespace VRP

open Filter Topology

variable {V C K : Type*}

section Plan

variable {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}

theorem Trace.start_le (hd : 0 ≤ P.durationMin) {η : ℝ} {x : Epochs V} {e r t : ℝ} {i : Option V} {p : List V}
    (h : Trace P δ limit η x e r i t p) : -η ≤ t ∧ t ≤ P.horizon + η := by
  have leg {j : Option V} {t' y : ℝ} (h : ApproxLeg P δ limit η i j t t' y) : -η ≤ t ∧ t ≤ P.horizon + η := by
    obtain ⟨a, d, h1, h2, _⟩ := h
    have := abs_le.1 h2
    constructor <;> linarith [h1.start_nonneg, h1.le_horizon, h1.durationMin_le, this.1, this.2]
  cases p with
  | nil => exact leg h
  | cons v p => exact leg h.1

theorem Trace.congr {η e r : ℝ} {x x' : Epochs V} (p : List V) : ∀ i t, (∀ j ∈ p, x j = x' j) →
    Trace P δ limit η x' e r i t p → Trace P δ limit η x e r i t p := by
  induction p with
  | nil => exact fun _ _ _ h => h
  | cons v p ih =>
    intro i t hx h
    have hv := hx v (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [hv]
      exact h.1
    · rw [hv]
      exact h.2.1
    · rw [hv]
      exact ih _ _ (fun j hj => hx j (List.mem_cons_of_mem _ hj)) h.2.2

theorem spent_congr {r : ℝ} {x x' : Epochs V} {p : List V} (h : ∀ j ∈ p, x j = x' j) : spent x r p = spent x' r p := by
  unfold spent
  rw [List.map_congr_left fun j hj => by rw [h j hj]]

variable {N : Cells C (P.withCost δ limit)} {h ε η : ℝ}

/-- A kept pair holds a transfer whose cost is close to its price and to the threshold at once. -/
theorem Tight.exists_leg (hN : Tight N h ε) (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) (hη : 0 < η) (hε : ε < η)
    {i j : Option V} {c c' : C} (hij : i ≠ j) (hk : N.kept i c j c') :
    ∃ a d, ∃ y : ℝ, P.Box N.lower N.upper c c' a d ∧ 0 ≤ y ∧ δ i j a d = (y : WithTop ℝ) ∧ y ≤ N.price i c j c' + η ∧
      ((y - η : ℝ) : WithTop ℝ) ≤ limit := by
  have h1 := (hN.kept_iff i c j c' hij).1 hk
  have h2 := hN.le_price i c j c' hij hk
  obtain ⟨a, d, hb, ht, hle, hle'⟩ : ∃ a d, P.Box N.lower N.upper c c' a d ∧ δ i j a d ≠ ⊤ ∧
      δ i j a d ≤ ((N.price i c j c' + η : ℝ) : WithTop ℝ) ∧ δ i j a d ≤ limit + (η : ℝ) := by
    rcases le_total limit ((N.price i c j c' + ε : ℝ) : WithTop ℝ) with hl | hl
    · obtain ⟨a, d, hb, ht, hle⟩ := h1 (min η (η - ε)) (lt_min hη (by linarith))
      refine ⟨a, d, hb, ht, (hle.trans (add_le_add hl le_rfl)).trans ?_,
        hle.trans (add_le_add le_rfl (WithTop.coe_le_coe.2 (min_le_left _ _)))⟩
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by linarith [min_le_right η (η - ε)])
    · obtain ⟨a, d, hb, ht, hle⟩ := h2 (min η (η - ε)) (lt_min hη (by linarith))
      refine ⟨a, d, hb, ht, hle.trans ?_, hle.trans (add_le_add hl (WithTop.coe_le_coe.2 (min_le_left _ _)))⟩
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by linarith [min_le_right η (η - ε)])
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 ht
  rw [← hy] at hle hle'
  refine ⟨a, d, y, hb, ?_, hy.symm, WithTop.coe_le_coe.1 hle, ?_⟩
  · have := hδ i j a d hb.2.2
    rw [← hy] at this
    exact_mod_cast this
  · cases limit with
    | top => exact le_top
    | coe l =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at hle'
      exact WithTop.coe_le_coe.2 (by linarith)

theorem Tight.approxLeg (hN : Tight N h ε) (hη : h ≤ η) {i j : Option V} {c c' : C} {a d y t t' : ℝ}
    (hb : P.Box N.lower N.upper c c' a d) (hη' : 0 < η) (hy : δ i j a d = (y : WithTop ℝ))
    (hl : ((y - η : ℝ) : WithTop ℝ) ≤ limit) (ht : N.lower c ≤ t ∧ t ≤ N.upper c)
    (ht' : N.lower c' ≤ t' ∧ t' ≤ N.upper c') : ApproxLeg P δ limit η i j t t' y := by
  refine ⟨a, d, hb.2.2, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, hy ▸ WithTop.coe_le_coe.2 (by linarith), hl⟩
  · linarith [hb.1.1, ht.2, hN.width_le c]
  · linarith [hb.1.2, ht.1, hN.width_le c]
  · linarith [hb.2.1.1, ht'.2, hN.width_le c']
  · linarith [hb.2.1.2, ht'.1, hN.width_le c']

/-- The stops of a plan, traced by points of the boxes it uses. -/
theorem Tight.exists_trace (hN : Tight N h ε) (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d)
    (hd : 0 ≤ P.durationMin) (hs : ∀ j, 0 ≤ P.stayMin j) (hη : 0 < η) (hh : h ≤ η) (hε : ε < η)
    (q : List (V × C × C)) (c' : C) : ∀ i c t, (q = [] → i ≠ none) → (∀ v, i = some v → v ∉ q.map Prod.fst) →
      (q.map Prod.fst).Nodup → (∀ a ∈ legsFrom i c q c', N.kept a.1 a.2.1 a.2.2.1 a.2.2.2) →
      (∀ s ∈ q, ∃ θ σ, N.lower s.2.1 ≤ θ ∧ θ ≤ N.upper s.2.1 ∧ N.lower s.2.2 ≤ σ ∧ σ ≤ N.upper s.2.2 ∧
        P.Stay s.1 θ σ) → (N.lower c ≤ t ∧ t ≤ N.upper c) →
      ∃ (x : Epochs V) (e r : ℝ), Trace P δ limit η x e r i t (q.map Prod.fst) ∧ (0 ≤ e ∧ e ≤ P.horizon) ∧
        (∀ j, x j = 0 ∨ j ∈ q.map Prod.fst ∧ (0 ≤ (x j).1 ∧ (x j).1 ≤ P.horizon) ∧
          (0 ≤ (x j).2.1 ∧ (x j).2.1 ≤ P.horizon + η) ∧ (0 ≤ (x j).2.2 ∧ (x j).2.2 ≤ spent x r (q.map Prod.fst) ∧
            (((x j).2.2 - η : ℝ) : WithTop ℝ) ≤ limit)) ∧
        (0 ≤ r ∧ r ≤ spent x r (q.map Prod.fst) ∧ ((r - η : ℝ) : WithTop ℝ) ≤ limit) ∧
        spent x r (q.map Prod.fst) ≤ ((legsFrom i c q c').map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum +
          (q.length + 1) * η := by
  classical
  induction q with
  | nil =>
    intro i c t hi _ _ hk _ ht
    obtain ⟨a, d, y, hb, h0, hy, hp, hl⟩ := hN.exists_leg hδ hη hε (hi rfl) (hk (i, c, none, c') (by simp [legsFrom]))
    refine ⟨0, a + d, y, hN.approxLeg hh hb hη hy hl ht hb.2.1, ⟨?_, hb.2.2.le_horizon⟩, fun j => .inl rfl,
      ⟨h0, by simp [spent], hl⟩, by simpa [spent, legsFrom] using hp⟩
    exact add_nonneg hb.2.2.start_nonneg (hd.trans hb.2.2.durationMin_le)
  | cons s q ih =>
    intro i c t _ hi hn hk hst ht
    obtain ⟨v, b, b'⟩ := s
    have hn' := List.nodup_cons.1 hn
    obtain ⟨θ, σ, k1, k2, k3, k4, hsv⟩ := hst (v, b, b') (by simp)
    obtain ⟨a, d, y, hb, h0, hy, hp, hl⟩ := hN.exists_leg hδ hη hε (fun e => hi _ e (by simp) : i ≠ some v)
      (hk (i, c, some v, b) (by simp [legsFrom]))
    obtain ⟨x, e, r, h1, h2, h3, h4, h5⟩ := ih (some v) b' σ (by simp)
      (fun w e => by obtain rfl := Option.some.inj e; exact hn'.1) hn'.2
      (fun a ha => hk a (List.mem_cons_of_mem _ ha)) (fun s hs => hst s (List.mem_cons_of_mem _ hs)) ⟨k3, k4⟩
    have same : ∀ j ∈ q.map Prod.fst, Function.update x v (θ, σ, y) j = x j := fun j hj =>
      Function.update_of_ne (by rintro rfl; exact hn'.1 hj) _ _
    have hsp : spent (Function.update x v (θ, σ, y)) r (v :: q.map Prod.fst) = y + spent x r (q.map Prod.fst) := by
      rw [← spent_congr same]
      simp [spent, add_assoc]
    have hpos : 0 ≤ spent x r (q.map Prod.fst) := h4.1.trans h4.2.1
    refine ⟨Function.update x v (θ, σ, y), e, r, ⟨?_, ?_, ?_⟩, h2, fun j => ?_, ⟨h4.1, ?_, h4.2.2⟩, ?_⟩
    · simpa using hN.approxLeg hh hb hη hy hl ht ⟨k1, k2⟩
    · simpa using hsv
    · simpa using h1.congr _ _ _ same
    · by_cases hj : j = v
      · subst hj
        refine .inr ⟨by simp, ?_⟩
        rw [List.map_cons, hsp]
        simp only [Function.update_self]
        have hst := hsv.stayMin_le
        exact ⟨⟨hsv.arrival_nonneg, hsv.le_horizon⟩, ⟨by linarith [hsv.arrival_nonneg, hs j], (h1.start_le hd).2⟩,
          h0, by linarith, hl⟩
      · rw [List.map_cons, hsp, Function.update_of_ne hj]
        rcases h3 j with h | ⟨m1, m2, m3, m4, m5, m6⟩
        · exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ m1, m2, m3, m4, by linarith, m6⟩
    · rw [List.map_cons, hsp]
      linarith [h4.2.1]
    · rw [List.map_cons, hsp]
      simp only [legsFrom, List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith

/-- Every plan gives an approximate solution, whose costs are each at most the total of the craft and close to the
threshold. -/
theorem Tight.exists_approx [Fintype V] [Fintype K] (hN : Tight N h ε) (hT : 0 ≤ P.horizon)
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) (hd : 0 ≤ P.durationMin) (hs : ∀ j, 0 ≤ P.stayMin j) (hη : 0 < η)
    (hη1 : η ≤ 1) (hh : h ≤ η) (hε : ε < η) {ℓ : WithTop ℝ} (Q : CellPlan N) (hQ : (Q.cost : WithTop ℝ) ≤ ℓ) :
    ∃ (ρ : K → {l : List V // l.Nodup}) (x : Schedule V K), Approx P δ limit ℓ (Fintype.card V + 1) η ρ x ∧
      ∀ k, let good (y : ℝ) := 0 ≤ y ∧ y ≤ spent (x k).1 (x k).2.2.2 (ρ k).1 ∧
          (y = 0 ∨ ((y - η : ℝ) : WithTop ℝ) ≤ limit)
        (∀ j, (0 ≤ ((x k).1 j).1 ∧ ((x k).1 j).1 ≤ P.horizon + 1) ∧
          (0 ≤ ((x k).1 j).2.1 ∧ ((x k).1 j).2.1 ≤ P.horizon + 1) ∧ good ((x k).1 j).2.2) ∧
        (-1 ≤ (x k).2.1 ∧ (x k).2.1 ≤ P.horizon + 1) ∧ (0 ≤ (x k).2.2.1 ∧ (x k).2.2.1 ≤ P.horizon + 1) ∧
        good (x k).2.2.2 := by
  have craft (k : K) : ∃ (x : Epochs V) (t e r : ℝ),
      ((Q.stops k).map Prod.fst ≠ [] → Trace P δ limit η x e r none t ((Q.stops k).map Prod.fst)) ∧
      ((Q.stops k).map Prod.fst = [] → r = 0) ∧
      spent x r ((Q.stops k).map Prod.fst) - (Fintype.card V + 1) * η ≤
        ((legs (Q.launch k) (Q.stops k) (Q.finish k)).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum ∧
      let good (y : ℝ) := 0 ≤ y ∧ y ≤ spent x r ((Q.stops k).map Prod.fst) ∧ (y = 0 ∨ ((y - η : ℝ) : WithTop ℝ) ≤ limit)
      (∀ j, (0 ≤ (x j).1 ∧ (x j).1 ≤ P.horizon + 1) ∧ (0 ≤ (x j).2.1 ∧ (x j).2.1 ≤ P.horizon + 1) ∧ good (x j).2.2) ∧
        (-1 ≤ t ∧ t ≤ P.horizon + 1) ∧ (0 ≤ e ∧ e ≤ P.horizon + 1) ∧ good r := by
    have hT1 : 0 ≤ P.horizon + 1 := by linarith
    have hk := Q.kept k
    have hst := Q.stay k
    have hn := Q.nodup k
    cases hq : Q.stops k with
    | nil =>
      refine ⟨0, 0, 0, 0, by simp, by simp, ?_, ?_⟩
      · simp only [spent, List.map_nil, List.sum_nil, legs]
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card V + 1) hη.le]
      · simp [spent, hT1]
    | cons s q =>
      rw [hq] at hk hst hn
      obtain ⟨a, d, y, hb, _⟩ := hN.exists_leg hδ hη hε (by simp : (none : Option V) ≠ some s.1)
        (hk (none, Q.launch k, some s.1, s.2.1) (by simp [legs, legsFrom]))
      obtain ⟨x, e, r, h1, h2, h3, h4, h5⟩ := hN.exists_trace hδ hd hs hη hh hε (s :: q) (Q.finish k) none
        (Q.launch k) (N.lower (Q.launch k)) (by simp) (by simp) hn hk (fun s hs => by
          obtain ⟨θ, σ, k1, k2, k3, k4, h⟩ := hst s hs
          exact ⟨θ, σ, k1, k2, k3, k4, h.1, h.2, h.3, h.4, h.5, h.6⟩) ⟨le_rfl, hb.1.1.trans hb.1.2⟩
      have ht := h1.start_le hd
      have hlen : ((s :: q).length : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (List.length_map (f := Prod.fst) (as := s :: q)) ▸ hn.length_le_card
      refine ⟨x, N.lower (Q.launch k), e, r, fun _ => h1, by simp, ?_, fun j => ?_, ⟨by linarith, by linarith⟩,
        ⟨h2.1, by linarith⟩, h4.1, h4.2.1, .inr h4.2.2⟩
      · have := mul_le_mul_of_nonneg_right hlen hη.le
        simp only [legs]
        linarith
      · rcases h3 j with h | ⟨_, m2, m3, m4⟩
        · rw [h]
          exact ⟨⟨le_rfl, hT1⟩, ⟨le_rfl, hT1⟩, le_rfl, h4.1.trans h4.2.1, .inl rfl⟩
        · exact ⟨⟨m2.1, by linarith⟩, ⟨m3.1, by linarith⟩, m4.1, m4.2.1, .inr m4.2.2⟩
  choose x t e r h1 h2 h3 h4 using craft
  refine ⟨fun k => ⟨(Q.stops k).map Prod.fst, Q.nodup k⟩, fun k => (x k, t k, e k, r k),
    ⟨h1, h2, Q.assigned, Q.capacity, fun k => ?_, ?_⟩, h4⟩
  · exact (WithTop.coe_le_coe.2 (h3 k)).trans (Q.budget k)
  · exact (WithTop.coe_le_coe.2 (Finset.sum_le_sum fun k _ => h3 k)).trans hQ

end Plan

/-- The optimum of the relaxation, infinite if it has no solution. -/
noncomputable def Cells.optimum [Fintype V] [Fintype C] [Fintype K] {P : Mission V K ℝ} (N : Cells C P) : EReal :=
  ⨅ (z) (w) (u) (_ : CellRelaxation N z w u), ((∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' : ℝ) : EReal)

/-- The optimum of the mission, infinite if it has no solution. -/
noncomputable def Mission.optimum [Fintype K] (P : Mission V K ℝ) : EReal :=
  ⨅ S : P.Solution, (S.cost : EReal)

section Convergence

variable [Fintype V] [Fintype K] {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}

/-- The optimum of the relaxation is at most that of the problem with the regularized cost, if prices respect (V1) and
no pair is dropped that (K) keeps. -/
theorem Cells.optimum_le [Fintype C] {N : Cells C (P.withCost δ limit)}
    (hp : ∀ i c j c', i ≠ j → N.kept i c j c' → ∀ t d, P.Box N.lower N.upper c c' t d →
      (N.price i c j c' : WithTop ℝ) ≤ δ i j t d)
    (hk : ∀ i c j c', i ≠ j → InfLe (P.Box N.lower N.upper c c') (δ i j) limit → N.kept i c j c')
    (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin) :
    N.optimum ≤ (P.withCost (P.envelope δ) limit).optimum := by
  have : Nonempty C := ⟨(N.cover 0 le_rfl hT).choose⟩
  refine le_iInf fun S => ?_
  obtain ⟨Q, hQ⟩ := Mission.Solution.exists_plan (P := P.withCost δ limit) (N.carries_envelope hp hk hd) S
  obtain ⟨z, w, u, h, he⟩ := Q.relax
  unfold Cells.optimum
  refine iInf_le_of_le z ?_
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le u ?_
  exact iInf_le_of_le h (EReal.coe_le_coe_iff.2 (he.trans_le hQ))

theorem Tight.optimum_le [Fintype C] {N : Cells C (P.withCost δ limit)} {h ε : ℝ} (hN : Tight N h ε)
    (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin) : N.optimum ≤ (P.withCost (P.envelope δ) limit).optimum :=
  Cells.optimum_le hN.price_le (fun i c j c' hij => (hN.kept_iff i c j c' hij).2) hT hd

variable {C : ℕ → Type*} [∀ q, Fintype (C q)] {N : ∀ q, Cells (C q) (P.withCost δ limit)} {h ε : ℕ → ℝ}

/-- If relaxations of cost at most `ℓ` keep appearing as the cells shrink, the regularized problem has a solution of cost
at most `ℓ`. Something must bound the costs: `ℓ`, the threshold or the budgets. -/
theorem exists_solution_of_frequently (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin) (hs : ∀ j, 0 ≤ P.stayMin j)
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) (hN : ∀ q, Tight (N q) (h q) (ε q)) (hh : Tendsto h atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) {ℓ : WithTop ℝ} (hfin : ℓ ≠ ⊤ ∨ limit ≠ ⊤ ∨ ∀ k, P.budget k ≠ ⊤)
    (hf : ∃ᶠ q in atTop, ∃ z w u, CellRelaxation (N q) z w u ∧
      ((∑ k, ∑ i, ∑ c, ∑ j, ∑ c', (N q).price i c j c' * z k i c j c' : ℝ) : WithTop ℝ) ≤ ℓ) :
    ∃ S : (P.withCost (P.envelope δ) limit).Solution, (S.cost : WithTop ℝ) ≤ ℓ := by
  let m : ℝ := Fintype.card V + 1
  have hm : 0 ≤ m := by positivity
  have bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ η, 0 < η → η ≤ 1 → ∀ s : K → ℝ, (∀ k, 0 ≤ s k) →
      (∀ k, ((s k - m * η : ℝ) : WithTop ℝ) ≤ P.budget k) → ((∑ k, (s k - m * η) : ℝ) : WithTop ℝ) ≤ ℓ →
      ∀ k y, y ≤ s k → (y = 0 ∨ ((y - η : ℝ) : WithTop ℝ) ≤ limit) → y ≤ M := by
    rcases hfin with hf | hf | hf
    · obtain ⟨l, rfl⟩ := WithTop.ne_top_iff_exists.1 hf
      refine ⟨|l| + Fintype.card K * m, by positivity, fun η h0 h1 s hs _ ht k y hy _ => ?_⟩
      have h2 := WithTop.coe_le_coe.1 ht
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      have h3 := Finset.single_le_sum (fun k _ => hs k) (Finset.mem_univ k)
      have h4 : (Fintype.card K : ℝ) * (m * η) ≤ Fintype.card K * m :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hm h1) (by positivity)
      linarith [le_abs_self l]
    · obtain ⟨l, rfl⟩ := WithTop.ne_top_iff_exists.1 hf
      refine ⟨|l| + 1, by positivity, fun η h0 h1 s _ _ _ k y _ hy => ?_⟩
      rcases hy with rfl | hy
      · positivity
      · linarith [WithTop.coe_le_coe.1 hy, le_abs_self l]
    · choose F hF using fun k => WithTop.ne_top_iff_exists.1 (hf k)
      refine ⟨∑ k, |F k| + m, add_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg (F k)) hm, fun η h0 h1 s _ hb _ k y hy _ => ?_⟩
      have h2 := hb k
      rw [← hF k] at h2
      have h3 := Finset.single_le_sum (f := fun k => |F k|) (fun k _ => abs_nonneg (F k)) (Finset.mem_univ k)
      have h4 : m * η ≤ m := mul_le_of_le_one_right hm h1
      linarith [WithTop.coe_le_coe.1 h2, le_abs_self (F k)]
  obtain ⟨M, hM, bound⟩ := bound
  refine Mission.exists_solution (m := m) (B := P.horizon + 1 + M) hδ fun η hη => ?_
  have hη' : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨q, ⟨z, w, u, hz, hl⟩, h1, h2⟩ := (hf.and_eventually
    ((hh.eventually (gt_mem_nhds hη')).and (hε.eventually (gt_mem_nhds hη')))).exists
  have : Nonempty (C q) := ⟨((N q).cover 0 le_rfl hT).choose⟩
  obtain ⟨Q, hQ⟩ := hz.exists_plan
  obtain ⟨ρ, x, hx, hB⟩ := (hN q).exists_approx hT hδ hd hs hη' (min_le_right _ _) h1.le h2 Q (hQ ▸ hl)
  have hy (k : K) (y : ℝ) (h : y ≤ spent (x k).1 (x k).2.2.2 (ρ k).1)
      (h' : y = 0 ∨ ((y - min η 1 : ℝ) : WithTop ℝ) ≤ limit) : y ≤ M :=
    bound _ hη' (min_le_right _ _) _ (fun k => (hB k).2.2.2.1.trans (hB k).2.2.2.2.1) hx.budget hx.total k y h h'
  refine ⟨ρ, x, hx.mono hm (min_le_left _ _), fun k => ⟨fun j => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    fun k => ⟨fun j => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩ <;> obtain ⟨b1, b2, b3, b4⟩ := hB k <;> simp only [Schedule.const]
  · linarith [(b1 j).1.1]
  · linarith [(b1 j).2.1.1]
  · linarith [(b1 j).2.2.1]
  · linarith [b2.1]
  · linarith [b3.1]
  · linarith [b4.1]
  · linarith [(b1 j).1.2]
  · linarith [(b1 j).2.1.2]
  · linarith [hy k _ (b1 j).2.2.2.1 (b1 j).2.2.2.2]
  · linarith [b2.2]
  · linarith [b3.2]
  · linarith [hy k _ b4.2.1 b4.2.2]

/-- As the cells shrink and the prices tighten, the optimum of the relaxation tends to that of the problem with the
regularized cost, also when that one has no solution and the optimum is infinite. -/
theorem tendsto_optimum (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin) (hs : ∀ j, 0 ≤ P.stayMin j)
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) (hN : ∀ q, Tight (N q) (h q) (ε q)) (hh : Tendsto h atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun q => (N q).optimum) atTop (𝓝 (P.withCost (P.envelope δ) limit).optimum) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun q => ((hN q).optimum_le hT hd).trans_lt ha⟩
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  by_contra hn
  obtain ⟨S, hS⟩ := exists_solution_of_frequently (ℓ := (b : WithTop ℝ)) hT hd hs hδ hN hh hε
    (.inl WithTop.coe_ne_top) ((not_eventually.1 hn).mono fun q hq => by
      have hlt := (not_lt.1 hq).trans_lt hab
      simp only [Cells.optimum, iInf_lt_iff] at hlt
      obtain ⟨z, w, u, hz, hlt⟩ := hlt
      exact ⟨z, w, u, hz, WithTop.coe_le_coe.2 (EReal.coe_lt_coe_iff.1 hlt).le⟩)
  exact (hb.trans_le (iInf_le _ S)).not_ge (EReal.coe_le_coe_iff.2 (WithTop.coe_le_coe.1 hS))

/-- If the regularized problem has no solution, and the threshold or every budget is finite, the relaxation has none
either once the cells are small enough. -/
theorem eventually_infeasible (hT : 0 ≤ P.horizon) (hd : 0 ≤ P.durationMin) (hs : ∀ j, 0 ≤ P.stayMin j)
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) (hN : ∀ q, Tight (N q) (h q) (ε q)) (hh : Tendsto h atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0)) (hfin : limit ≠ ⊤ ∨ ∀ k, P.budget k ≠ ⊤)
    (hP : IsEmpty (P.withCost (P.envelope δ) limit).Solution) :
    ∀ᶠ q in atTop, ∀ z w u, ¬ CellRelaxation (N q) z w u := by
  by_contra hn
  obtain ⟨S, _⟩ := exists_solution_of_frequently (ℓ := ⊤) hT hd hs hδ hN hh hε (.inr hfin)
    ((not_eventually.1 hn).mono fun q hq => by
      push Not at hq
      obtain ⟨z, w, u, hz⟩ := hq
      exact ⟨z, w, u, hz, le_top⟩)
  exact hP.false S

end Convergence

end VRP
