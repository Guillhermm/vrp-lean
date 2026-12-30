import VrpLean.BoxCosts
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# The regularized cost

`Mission.envelope` is the lower semicontinuous envelope of a cost: at each point, the smallest limit of costs of nearby
points of the domain. `Tight` gathers what the convergence theorem asks of the cells, and
`Cells.carries_envelope` says that such cells also carry the transfers of the regularized problem.
-/

namespace VRP

open Filter Topology

variable {V C K : Type*}

/-- Points of the domain arbitrarily close to `(t, d)` have cost at most `x`, up to an arbitrarily small error. -/
def Mission.Near (P : Mission V K ℝ) (f : ℝ → ℝ → WithTop ℝ) (t d x : ℝ) : Prop :=
  ∀ ε > 0, ∃ t' d', P.Domain t' d' ∧ |t' - t| < ε ∧ |d' - d| < ε ∧ f t' d' ≤ ((x + ε : ℝ) : WithTop ℝ)

open Classical in
/-- The lower semicontinuous envelope of the cost on the domain, infinite where no nearby cost stays bounded. -/
noncomputable def Mission.envelope (P : Mission V K ℝ) (δ : Option V → Option V → ℝ → ℝ → WithTop ℝ)
    (i j : Option V) (t d : ℝ) : WithTop ℝ :=
  if ∃ x, P.Near (δ i j) t d x then ((sInf {x | P.Near (δ i j) t d x} : ℝ) : WithTop ℝ) else ⊤

section Envelope

variable {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ}

theorem Mission.Near.nonneg (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {i j : Option V} {t d x : ℝ}
    (h : P.Near (δ i j) t d x) : 0 ≤ x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t', d', h1, _, _, h2⟩ := h ε hε
  exact_mod_cast (hδ i j t' d' h1).trans h2

theorem Mission.Near.envelope_le (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {i j : Option V} {t d x : ℝ}
    (h : P.Near (δ i j) t d x) : P.envelope δ i j t d ≤ x := by
  rw [Mission.envelope, ite_eq_left ⟨x, h⟩]
  exact WithTop.coe_le_coe.2 (csInf_le ⟨0, fun _ hy => hy.nonneg hδ⟩ h)

theorem Mission.near_of_envelope {i j : Option V} {t d x : ℝ} (h : P.envelope δ i j t d = x) :
    P.Near (δ i j) t d x := by
  unfold Mission.envelope at h
  split_ifs at h with hx
  swap
  · exact absurd h WithTop.top_ne_coe
  obtain rfl := WithTop.coe_injective h
  intro ε hε
  obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt (s := {x | P.Near (δ i j) t d x}) hx (lt_add_of_pos_right (sInf {x | P.Near (δ i j) t d x}) (half_pos hε))
  obtain ⟨t', d', h1, h2, h3, h4⟩ := hy (ε / 2) (half_pos hε)
  exact ⟨t', d', h1, by linarith, by linarith, h4.trans (WithTop.coe_le_coe.2 (by linarith))⟩

/-- The regularized cost is at most the cost, so the regularized problem is a relaxation of the original one. -/
theorem Mission.envelope_le_cost (hδ : ∀ i j t d, P.Domain t d → 0 ≤ δ i j t d) {i j : Option V} {t d : ℝ}
    (h : P.Domain t d) : P.envelope δ i j t d ≤ δ i j t d := by
  cases hx : δ i j t d with
  | top => exact le_top
  | coe x =>
    refine Mission.Near.envelope_le hδ fun ε hε => ⟨t, d, h, by simpa, by simpa, ?_⟩
    rw [hx]
    exact WithTop.coe_le_coe.2 (by linarith)

end Envelope

/-- The infimum of `f` over `s` is finite and at most `x`. -/
def InfLe (s : ℝ → ℝ → Prop) (f : ℝ → ℝ → WithTop ℝ) (x : WithTop ℝ) : Prop :=
  ∀ ε > 0, ∃ t d, s t d ∧ f t d ≠ ⊤ ∧ f t d ≤ x + (ε : ℝ)

/-- What the convergence theorem asks of the cells, up to a width `h` and a price error `ε`. -/
structure Tight {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ} {limit : WithTop ℝ}
    (N : Cells C (P.withCost δ limit)) (h ε : ℝ) : Prop where
  width_le : ∀ c, N.upper c - N.lower c ≤ h
  /-- (V1): a price is at most the cost everywhere in its box. -/
  price_le : ∀ i c j c', i ≠ j → N.kept i c j c' → ∀ t d, P.Box N.lower N.upper c c' t d →
    (N.price i c j c' : WithTop ℝ) ≤ δ i j t d
  /-- (K): a pair is kept exactly if the infimum of the cost over its box is finite and within the threshold. -/
  kept_iff : ∀ i c j c', i ≠ j → (N.kept i c j c' ↔ InfLe (P.Box N.lower N.upper c c') (δ i j) limit)
  /-- (E): a price is within `ε` of the infimum of the cost over its box. -/
  le_price : ∀ i c j c', i ≠ j → N.kept i c j c' →
    InfLe (P.Box N.lower N.upper c c') (δ i j) ((N.price i c j c' + ε : ℝ) : WithTop ℝ)

theorem exists_frequently_eq {ι : Type*} [Finite ι] (f : ℕ → ι) : ∃ a, ∃ᶠ n in atTop, f n = a := by
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
  exact hn _ rfl

/-- The box of a regularized transfer is the one that contains infinitely many of the points that define its cost. Only
(V1) and one half of (K) are used. -/
theorem Cells.carries_envelope [Finite C] {P : Mission V K ℝ} {δ : Option V → Option V → ℝ → ℝ → WithTop ℝ}
    {limit : WithTop ℝ} {N : Cells C (P.withCost δ limit)}
    (hp : ∀ i c j c', i ≠ j → N.kept i c j c' → ∀ t d, P.Box N.lower N.upper c c' t d →
      (N.price i c j c' : WithTop ℝ) ≤ δ i j t d)
    (hk : ∀ i c j c', i ≠ j → InfLe (P.Box N.lower N.upper c c') (δ i j) limit → N.kept i c j c')
    (hd : 0 ≤ P.durationMin) :
    N.Carries (P.withCost (P.envelope δ) limit) := by
  intro i j t t' hij hl
  obtain ⟨hx, hlim⟩ := hl.admissible
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hx
  have hcost : (P.withCost (P.envelope δ) limit).cost i j t (t' - t) = x := by simp [Mission.withCost, ← hx]
  rw [← hx] at hlim
  have near := Mission.near_of_envelope hx.symm
  choose a d h1 h2 h3 h4 using fun n : ℕ => near (1 / ((n : ℝ) + 1)) (by positivity)
  have cover (n : ℕ) := N.cover (a n) (h1 n).start_nonneg (by
    have := h1 n
    exact (le_add_of_nonneg_right (hd.trans this.durationMin_le)).trans this.le_horizon)
  have cover' (n : ℕ) := N.cover (a n + d n) (add_nonneg (h1 n).start_nonneg (hd.trans (h1 n).durationMin_le))
    (h1 n).le_horizon
  choose c hc using cover
  choose c' hc' using cover'
  obtain ⟨⟨e, e'⟩, hf⟩ := exists_frequently_eq fun n => (c n, c' n)
  have pick (η : ℝ) (hη : 0 < η) : ∃ s r, P.Box N.lower N.upper e e' s r ∧ |s - t| < η ∧ |r - (t' - t)| < η ∧
      δ i j s r ≤ ((x + η : ℝ) : WithTop ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn, hmn⟩ := (hf.and_eventually (eventually_ge_atTop m)).exists
    have hlt : 1 / ((n : ℝ) + 1) < η :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans_lt hm
    simp only [Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact ⟨a n, d n, ⟨hc n, hc' n, h1 n⟩, (h2 n).trans hlt, (h3 n).trans hlt,
      (h4 n).trans (WithTop.coe_le_coe.2 (by linarith))⟩
  have hke : N.kept i e j e' := hk i e j e' hij fun η hη => by
    obtain ⟨s, r, h1, _, _, h4⟩ := pick η hη
    refine ⟨s, r, h1, ne_top_of_le_ne_top WithTop.coe_ne_top h4, h4.trans ?_⟩
    rw [WithTop.coe_add]
    gcongr
  refine ⟨e, e', ⟨?_, ?_⟩, ⟨?_, ?_⟩, hke, ?_⟩
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨s, r, h1, h2, _, _⟩ := pick η hη
    linarith [h1.1.1, (abs_lt.1 h2).2]
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨s, r, h1, h2, _, _⟩ := pick η hη
    linarith [h1.1.2, (abs_lt.1 h2).1]
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨s, r, h1, h2, h3, _⟩ := pick (η / 2) (half_pos hη)
    linarith [h1.2.1.1, (abs_lt.1 h2).2, (abs_lt.1 h3).2]
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨s, r, h1, h2, h3, _⟩ := pick (η / 2) (half_pos hη)
    linarith [h1.2.1.2, (abs_lt.1 h2).1, (abs_lt.1 h3).1]
  · rw [hcost]
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨s, r, h1, _, _, h4⟩ := pick η hη
    exact WithTop.coe_le_coe.1 ((hp i e j e' hij hke s r h1).trans h4)

end VRP
