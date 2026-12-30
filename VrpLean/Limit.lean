import VrpLean.Envelope
import Mathlib.Topology.Sequences

/-!
# Limits of approximate solutions

An approximate solution has fixed routes, real arrival and departure times, and transfers whose times and costs are off
by at most `η`. `Mission.exists_solution` says that if there are approximate solutions for every `η > 0`, with costs
in a fixed range, then the regularized problem has a solution, and it costs no more.
-/

namespace VRP

open Filter Topology

variable {V K : Type*}

/-- The arrival time, departure time and arriving transfer cost of each target, for one craft. -/
abbrev Epochs (V : Type*) := V → ℝ × ℝ × ℝ

section Trace

variable (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ) (limit : WithTop ℝ)

/-- Within `η` of the transfer from `i` at `t` to `j` at `t'` there is one of the domain that costs about `y`. -/
def ApproxLeg (η : ℝ) (i j : Option V) (t t' y : ℝ) : Prop :=
  ∃ a d, P.Domain a d ∧ |a - t| ≤ η ∧ |a + d - t'| ≤ η ∧ δ i j a d ≤ ((y + η : ℝ) : WithTop ℝ) ∧
    ((y - η : ℝ) : WithTop ℝ) ≤ limit

/-- From body `i` at time `t`, the targets in order at the times `x`, and the return at time `e` with cost `r`. -/
def Trace (η : ℝ) (x : Epochs V) (e r : ℝ) : Option V → ℝ → List V → Prop
  | i, t, [] => ApproxLeg P δ limit η i none t e r
  | i, t, v :: p => ApproxLeg P δ limit η i (some v) t (x v).1 (x v).2.2 ∧ P.Stay v (x v).1 (x v).2.1 ∧
      Trace η x e r (some v) (x v).2.1 p

end Trace

/-- The sum of the transfer costs along a route. -/
def spent (x : Epochs V) (r : ℝ) (p : List V) : ℝ :=
  (p.map fun v => (x v).2.2).sum + r

section Limit

variable {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}

theorem coe_le_of_tendsto {a : ℕ → ℝ} {b : ℝ} {m : WithTop ℝ} (h : Tendsto a atTop (𝓝 b))
    (ha : ∀ n, (a n : WithTop ℝ) ≤ m) : (b : WithTop ℝ) ≤ m := by
  cases m with
  | top => exact le_top
  | coe m => exact WithTop.coe_le_coe.2 (le_of_tendsto' h fun n => WithTop.coe_le_coe.1 (ha n))

theorem leg_limit (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {i j : Option V} {η t t' y : ℕ → ℝ}
    {t₀ t₁ y₀ : ℝ} (h : ∀ n, ApproxLeg P δ limit (η n) i j (t n) (t' n) (y n)) (hη : Tendsto η atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 t₀)) (ht' : Tendsto t' atTop (𝓝 t₁)) (hy : Tendsto y atTop (𝓝 y₀)) :
    (P.withCost (P.envelope δ) limit).Leg i j t₀ t₁ ∧
      (P.withCost (P.envelope δ) limit).cost i j t₀ (t₁ - t₀) ≤ y₀ := by
  choose a d h1 h2 h3 h4 h5 using h
  have near : P.Near (δ i j) t₀ (t₁ - t₀) y₀ := by
    intro ε hε
    have hε' : 0 < ε / 4 := by positivity
    have close {f : ℕ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) : ∀ᶠ n in atTop, |f n - l| < ε / 4 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hf) _ hε'
    obtain ⟨n, e1, e2, e3, e4⟩ := ((close hη).and ((close ht).and ((close ht').and (close hy)))).exists
    have k2 := abs_le.1 (h2 n)
    have k3 := abs_le.1 (h3 n)
    rw [abs_lt] at e1 e2 e3 e4
    refine ⟨a n, d n, h1 n, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, (h4 n).trans (WithTop.coe_le_coe.2 ?_)⟩ <;>
      linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, k2.1, k2.2, k3.1, k3.2]
  have hle := near.envelope_le hδ
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hlim : (y₀ : WithTop ℝ) ≤ limit := coe_le_of_tendsto (by simpa using hy.sub hη) h5
  have h0 : Tendsto (fun n => t n + η n) atTop (𝓝 t₀) := by simpa using ht.add hη
  have h1' : Tendsto (fun n => t' n - η n) atTop (𝓝 t₁) := by simpa using ht'.sub hη
  have h2' : Tendsto (fun n => t' n - t n + 2 * η n) atTop (𝓝 (t₁ - t₀)) := by
    simpa using (ht'.sub ht).add (hη.const_mul 2)
  have h3' : Tendsto (fun n => t' n - t n - 2 * η n) atTop (𝓝 (t₁ - t₀)) := by
    simpa using (ht'.sub ht).sub (hη.const_mul 2)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hle.trans hlim⟩, ?_⟩
  · exact ge_of_tendsto' h0 fun n => by linarith [(h1 n).start_nonneg, (abs_le.1 (h2 n)).2]
  · exact le_of_tendsto' h1' fun n => by
      show _ ≤ P.horizon
      linarith [(h1 n).le_horizon, (abs_le.1 (h3 n)).1]
  · exact ge_of_tendsto' h2' fun n => by
      show P.durationMin ≤ _
      linarith [(h1 n).durationMin_le, (abs_le.1 (h2 n)).1, (abs_le.1 (h3 n)).2]
  · exact le_of_tendsto' h3' fun n => by
      show _ ≤ P.durationMax
      linarith [(h1 n).le_durationMax, (abs_le.1 (h2 n)).2, (abs_le.1 (h3 n)).1]
  · show P.envelope δ i j t₀ (t₁ - t₀) ≠ ⊤
    exact hx ▸ WithTop.coe_ne_top
  · show (P.envelope δ i j t₀ (t₁ - t₀)).untopD 0 ≤ y₀
    rw [← hx] at hle ⊢
    exact WithTop.coe_le_coe.1 hle

theorem stay_limit {j : V} {θ σ : ℕ → ℝ} {θ₀ σ₀ : ℝ} (h : ∀ n, P.Stay j (θ n) (σ n)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀)) : P.Stay j θ₀ σ₀ where
  arrival_nonneg := ge_of_tendsto' hθ fun n => (h n).arrival_nonneg
  le_horizon := le_of_tendsto' hθ fun n => (h n).le_horizon
  ready_le := ge_of_tendsto' hθ fun n => (h n).ready_le
  le_due := le_of_tendsto' hθ fun n => (h n).le_due
  stayMin_le := le_of_tendsto_of_tendsto' (hθ.add_const _) hσ fun n => (h n).stayMin_le
  le_stayMax := coe_le_of_tendsto (hσ.sub hθ) fun n => (h n).le_stayMax

theorem trace_limit (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {η e r : ℕ → ℝ} {x : ℕ → Epochs V}
    {e₀ r₀ : ℝ} {x₀ : Epochs V} (hη : Tendsto η atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 e₀))
    (hr : Tendsto r atTop (𝓝 r₀)) (hx : ∀ v, Tendsto (fun n => x n v) atTop (𝓝 (x₀ v))) (p : List V) :
    ∀ i (t : ℕ → ℝ) t₀, Tendsto t atTop (𝓝 t₀) → (∀ n, Trace P δ limit (η n) (x n) (e n) (r n) i (t n) p) →
      (P.withCost (P.envelope δ) limit).ValidFrom i t₀ (p.map fun v => (v, (x₀ v).1, (x₀ v).2.1)) e₀ ∧
        (P.withCost (P.envelope δ) limit).costFrom i t₀ (p.map fun v => (v, (x₀ v).1, (x₀ v).2.1)) e₀ ≤
          spent x₀ r₀ p := by
  induction p with
  | nil =>
    intro i t t₀ ht h
    have := leg_limit hδ h hη ht he hr
    simpa [Mission.ValidFrom, Mission.costFrom, spent] using this
  | cons v p ih =>
    intro i t t₀ ht h
    have hθ := (continuous_fst.tendsto _).comp (hx v)
    have hσ := (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp (hx v))
    have hy := (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp (hx v))
    have h1 := leg_limit hδ (fun n => (h n).1) hη ht hθ hy
    have h2 := stay_limit (fun n => (h n).2.1) hθ hσ
    have h3 := ih (some v) _ _ hσ fun n => (h n).2.2
    refine ⟨⟨h1.1, ⟨h2.1, h2.2, h2.3, h2.4, h2.5, h2.6⟩, h3.1⟩, ?_⟩
    have e : spent x₀ r₀ (v :: p) = (x₀ v).2.2 + spent x₀ r₀ p := by simp [spent, add_assoc]
    rw [e]
    exact add_le_add h1.2 h3.2

theorem spent_limit {x : ℕ → Epochs V} {r : ℕ → ℝ} {x₀ : Epochs V} {r₀ : ℝ}
    (hx : ∀ v, Tendsto (fun n => x n v) atTop (𝓝 (x₀ v))) (hr : Tendsto r atTop (𝓝 r₀)) (p : List V) :
    Tendsto (fun n => spent (x n) (r n) p) atTop (𝓝 (spent x₀ r₀ p)) := by
  induction p with
  | nil => simpa [spent] using hr
  | cons v p ih =>
    have hy := (continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp (hx v))
    simpa [spent, add_assoc] using hy.add ih

end Limit

theorem tendsto_one_div_succ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans (by positivity), fun a ha => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hm

/-- The times and costs of all crafts: the epochs, the launch, the return and its cost. -/
abbrev Schedule (V K : Type*) := K → Epochs V × ℝ × ℝ × ℝ

/-- Routes `ρ` and a schedule `x` that solve the problem up to `η`, at a total cost of about `ℓ` at most. The constant
`m` is the number of transfers whose errors may add up. -/
structure Approx [Fintype K] (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ) (limit ℓ : WithTop ℝ)
    (m η : ℝ) (ρ : K → {l : List V // l.Nodup}) (x : Schedule V K) : Prop where
  trace : ∀ k, (ρ k).1 ≠ [] → Trace P δ limit η (x k).1 (x k).2.2.1 (x k).2.2.2 none (x k).2.1 (ρ k).1
  rest : ∀ k, (ρ k).1 = [] → (x k).2.2.2 = 0
  assigned : ∀ j, ∃! k, j ∈ (ρ k).1
  capacity : ∀ k, ((ρ k).1.map P.demand).sum ≤ P.capacity k
  budget : ∀ k, ((spent (x k).1 (x k).2.2.2 (ρ k).1 - m * η : ℝ) : WithTop ℝ) ≤ P.budget k
  total : ((∑ k, (spent (x k).1 (x k).2.2.2 (ρ k).1 - m * η) : ℝ) : WithTop ℝ) ≤ ℓ

theorem ApproxLeg.mono {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}
    {η η' : ℝ} (hη : η ≤ η') {i j : Option V} {t t' y : ℝ} (h : ApproxLeg P δ limit η i j t t' y) :
    ApproxLeg P δ limit η' i j t t' y := by
  obtain ⟨a, d, h1, h2, h3, h4, h5⟩ := h
  exact ⟨a, d, h1, h2.trans hη, h3.trans hη, h4.trans (WithTop.coe_le_coe.2 (by linarith)),
    (WithTop.coe_le_coe.2 (by linarith)).trans h5⟩

theorem Trace.mono {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ} {η η' : ℝ}
    (hη : η ≤ η') {x : Epochs V} {e r : ℝ} (p : List V) : ∀ i t, Trace P δ limit η x e r i t p →
      Trace P δ limit η' x e r i t p := by
  induction p with
  | nil => exact fun _ _ h => ApproxLeg.mono hη h
  | cons v p ih => exact fun _ _ h => ⟨h.1.mono hη, h.2.1, ih _ _ h.2.2⟩

theorem Approx.mono [Fintype K] {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ}
    {limit ℓ : WithTop ℝ} {m η η' : ℝ} {ρ : K → {l : List V // l.Nodup}} {x : Schedule V K} (hm : 0 ≤ m)
    (hη : η ≤ η') (h : Approx P δ limit ℓ m η ρ x) : Approx P δ limit ℓ m η' ρ x := by
  have hle := mul_le_mul_of_nonneg_left hη hm
  exact ⟨fun k hk => (h.trace k hk).mono hη _ _ _, h.rest, h.assigned, h.capacity,
    fun k => (WithTop.coe_le_coe.2 (by linarith)).trans (h.budget k),
    (WithTop.coe_le_coe.2 (Finset.sum_le_sum fun k _ => by linarith)).trans h.total⟩

/-- All times and costs equal to `b`. -/
def Schedule.const (b : ℝ) : Schedule V K := fun _ => (fun _ => (b, b, b), b, b, b)

/-- Approximate solutions for every error give a solution of the regularized problem. -/
theorem Mission.exists_solution [Fintype V] [Fintype K] {P : Mission V K ℝ}
    {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit ℓ : WithTop ℝ} {m B : ℝ}
    (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d)
    (h : ∀ η > 0, ∃ ρ x, Approx P δ limit ℓ m η ρ x ∧ x ∈ Set.Icc (Schedule.const (-B)) (Schedule.const B)) :
    ∃ S : (P.withCost (P.envelope δ) limit).Solution, (S.cost : WithTop ℝ) ≤ ℓ := by
  classical
  choose ρ x hx hB using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨ρ₀, hf⟩ := exists_frequently_eq ρ
  obtain ⟨φ, hφ, hρ⟩ := extraction_of_frequently_atTop hf
  obtain ⟨x₀, _, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => hB (φ n)
  have hη : Tendsto (fun n => 1 / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_succ.comp (hφ.comp hψ).tendsto_atTop
  have hk (k : K) : Tendsto (fun n => x (φ (ψ n)) k) atTop (𝓝 (x₀ k)) := tendsto_pi_nhds.1 hlim k
  have he (k : K) (v : V) : Tendsto (fun n => (x (φ (ψ n)) k).1 v) atTop (𝓝 ((x₀ k).1 v)) :=
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp (hk k)) v
  have h2 (k : K) := (continuous_snd.tendsto _).comp (hk k)
  have h3 (k : K) := (continuous_snd.tendsto _).comp (h2 k)
  have hr (k : K) : Tendsto (fun n => (x (φ (ψ n)) k).2.2.2) atTop (𝓝 (x₀ k).2.2.2) :=
    (continuous_snd.tendsto _).comp (h3 k)
  have ha (n : ℕ) : Approx P δ limit ℓ m (1 / ((φ (ψ n) : ℝ) + 1)) ρ₀ (x (φ (ψ n))) := hρ (ψ n) ▸ hx (φ (ψ n))
  have hs (k : K) : Tendsto (fun n => spent (x (φ (ψ n)) k).1 (x (φ (ψ n)) k).2.2.2 (ρ₀ k).1 -
      m * (1 / ((φ (ψ n) : ℝ) + 1))) atTop (𝓝 (spent (x₀ k).1 (x₀ k).2.2.2 (ρ₀ k).1)) := by
    simpa using (spent_limit (he k) (hr k) (ρ₀ k).1).sub (hη.const_mul m)
  have trip (k : K) (hne : (ρ₀ k).1 ≠ []) := trace_limit hδ hη ((continuous_fst.tendsto _).comp (h3 k)) (hr k) (he k)
    (ρ₀ k).1 none _ _ ((continuous_fst.tendsto _).comp (h2 k)) fun n => (ha n).trace k hne
  have hcost (k : K) : (P.withCost (P.envelope δ) limit).tripCost (x₀ k).2.1
      ((ρ₀ k).1.map fun v => (v, ((x₀ k).1 v).1, ((x₀ k).1 v).2.1)) (x₀ k).2.2.1 ≤
        spent (x₀ k).1 (x₀ k).2.2.2 (ρ₀ k).1 := by
    by_cases hne : (ρ₀ k).1 = []
    · have h0 : (x₀ k).2.2.2 = 0 := by
        refine tendsto_nhds_unique (hr k) ?_
        simp only [(ha _).rest k hne]
        exact tendsto_const_nhds
      simp [hne, h0, spent, Mission.tripCost]
    · have := (trip k hne).2
      cases hp : (ρ₀ k).1 with
      | nil => exact absurd hp hne
      | cons v p => rwa [hp] at this
  refine ⟨⟨fun k => (x₀ k).2.1, fun k => (ρ₀ k).1.map fun v => (v, ((x₀ k).1 v).1, ((x₀ k).1 v).2.1),
    fun k => (x₀ k).2.2.1, fun k hne => (trip k (by simpa using hne)).1, fun k => ?_, fun j => ?_, fun k => ?_,
    fun k => ?_⟩, ?_⟩
  · simpa [Function.comp_def] using (ρ₀ k).2
  · simpa [Function.comp_def] using (ha 0).assigned j
  · show (((List.map _ _).map Prod.fst).map P.demand).sum ≤ P.capacity k
    simpa [Function.comp_def] using (ha 0).capacity k
  · exact (WithTop.coe_le_coe.2 (hcost k)).trans (coe_le_of_tendsto (hs k) fun n => (ha n).budget k)
  · exact (WithTop.coe_le_coe.2 (Finset.sum_le_sum fun k _ => hcost k)).trans
      (coe_le_of_tendsto (tendsto_finsetSum _ fun k _ => hs k) fun n => (ha n).total)

end VRP
