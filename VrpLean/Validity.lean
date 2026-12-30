import VrpLean.CellNetwork
import Mathlib.Data.Fintype.Card

/-!
# The cell relaxation is valid

`Mission` is the interplanetary routing problem in continuous time and `CellRelaxation` its relaxation on time cells.
Every solution of the mission maps to a solution of the relaxation that costs no more (`Mission.Solution.relax`),
so a lower bound for the relaxation is a lower bound for the mission (`Mission.bound_le`).

The transfer cost is an arbitrary function: nothing here depends on orbital mechanics.
-/

namespace VRP

variable {V C K R : Type*}

/-- The transfer pairs of a trip, for a choice `cell` of a cell for each time. -/
def legsFrom (cell : R → C) (i : Option V) (c : C) : List (V × R × R) → R → List (Option V × C × Option V × C)
  | [], e => [(i, c, none, cell e)]
  | (v, θ, σ) :: p, e => (i, c, some v, cell θ) :: legsFrom cell (some v) (cell σ) p e

def legs (cell : R → C) (t : R) (p : List (V × R × R)) (e : R) : List (Option V × C × Option V × C) :=
  match p with
  | [] => []
  | s :: p => legsFrom cell none (cell t) (s :: p) e

/-- The stay pairs of a trip. -/
def stays (cell : R → C) (p : List (V × R × R)) : List (V × C × C) :=
  p.map fun s => (s.1, cell s.2.1, cell s.2.2)

section Path

variable (cell : R → C)

theorem legsFrom_arrive [DecidableEq V] [DecidableEq C] (j : V) (d : C) (p : List (V × R × R)) (e : R) : ∀ i c,
    (legsFrom cell i c p e).countP (fun a => a.2.2 = (some j, d)) =
      (stays cell p).countP (fun b => (b.1, b.2.1) = (j, d)) := by
  induction p with
  | nil => intro i c; simp [legsFrom, stays]
  | cons s p ih => intro i c; simp [legsFrom, stays, List.countP_cons, ih]

theorem legsFrom_depart [DecidableEq V] [DecidableEq C] (j : V) (d : C) (p : List (V × R × R)) (e : R) : ∀ i c,
    (legsFrom cell i c p e).countP (fun a => (a.1, a.2.1) = (some j, d)) =
      (stays cell p).countP (fun b => (b.1, b.2.2) = (j, d)) + if i = some j ∧ c = d then 1 else 0 := by
  induction p with
  | nil => intro i c; simp [legsFrom, stays, List.countP_cons]
  | cons s p ih =>
    intro i c
    rw [show legsFrom cell i c (s :: p) e = (i, c, some s.1, cell s.2.1) :: legsFrom cell (some s.1) (cell s.2.2) p e
      from rfl, show stays cell (s :: p) = (s.1, cell s.2.1, cell s.2.2) :: stays cell p from rfl, List.countP_cons,
      List.countP_cons, ih]
    simp

theorem legsFrom_launch (p : List (V × R × R)) (e : R) : ∀ i c,
    (legsFrom cell i c p e).countP (fun a => a.1 = none) = if i = none then 1 else 0 := by
  induction p with
  | nil => intro i c; simp [legsFrom, List.countP_cons]
  | cons s p ih => intro i c; simp [legsFrom, List.countP_cons, ih]

theorem legsFrom_back (p : List (V × R × R)) (e : R) : ∀ i c,
    (legsFrom cell i c p e).countP (fun a => a.2.2.1 = none) = 1 := by
  induction p with
  | nil => intro i c; simp [legsFrom]
  | cons s p ih => intro i c; simp [legsFrom, ih]

theorem legsFrom_visit [DecidableEq V] (j : V) (p : List (V × R × R)) (e : R) : ∀ i c,
    (legsFrom cell i c p e).countP (fun a => a.2.2.1 = some j) = (p.map Prod.fst).count j := by
  induction p with
  | nil => intro i c; simp [legsFrom]
  | cons s p ih => intro i c; simp [legsFrom, List.countP_cons, List.count_cons, ih]

theorem mem_legsFrom_some {a : Option V × C × Option V × C} (p : List (V × R × R)) (e : R) : ∀ v c,
    a ∈ legsFrom cell (some v) c p e →
      ∃ i, a.1 = some i ∧ (a.2.2.1 = none ∧ i ∈ v :: p.map Prod.fst ∨
        ∃ j, a.2.2.1 = some j ∧ [i, j] <:+: v :: p.map Prod.fst) := by
  induction p with
  | nil =>
    intro v c h
    obtain rfl := List.mem_singleton.1 h
    exact ⟨v, rfl, .inl ⟨rfl, by simp⟩⟩
  | cons s p ih =>
    intro v c h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨v, rfl, .inr ⟨s.1, rfl, [], p.map Prod.fst, by simp⟩⟩
    · obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨j, h1, h2⟩⟩ := ih _ _ h
      · exact ⟨i, hi, .inl ⟨h1, List.mem_cons_of_mem _ h2⟩⟩
      · exact ⟨i, hi, .inr ⟨j, h1, h2.trans (List.suffix_cons _ _).isInfix⟩⟩

/-- A transfer of a trip goes from the depot to a target, from a target to the next one, or back to the depot. -/
theorem mem_legs {a : Option V × C × Option V × C} {t : R} {p : List (V × R × R)} {e : R} (h : a ∈ legs cell t p e) :
    (a.1 = none ∧ ∃ j, a.2.2.1 = some j) ∨ (∃ i, a.1 = some i ∧ a.2.2.1 = none) ∨
      ∃ i j, a.1 = some i ∧ a.2.2.1 = some j ∧ [i, j] <:+: p.map Prod.fst := by
  cases p with
  | nil => simp [legs] at h
  | cons s p =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨rfl, s.1, rfl⟩
    · obtain ⟨i, hi, ⟨h1, _⟩ | ⟨j, h1, h2⟩⟩ := mem_legsFrom_some cell p e _ _ h
      · exact .inr (.inl ⟨i, hi, h1⟩)
      · exact .inr (.inr ⟨i, j, hi, h1, h2⟩)

end Path

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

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

section Counting

variable {α β : Type*} [BEq α] [LawfulBEq α] [Fintype β]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_count (l : List α) (f : β → α) (hf : Function.Injective f) (p : α → Prop) [DecidablePred p]
    (hp : ∀ a, p a ↔ ∃ b, a = f b) : ∑ b, (l.count (f b) : R) = (l.countP (p ·) : ℕ) := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : ∑ b, (if a = f b then (1 : R) else 0) = if p a then 1 else 0 := by
      split_ifs with hpa
      · obtain ⟨b, rfl⟩ := (hp a).1 hpa
        simp [hf.eq_iff]
      · exact Finset.sum_eq_zero fun b _ => ite_eq_right fun e => hpa ((hp a).2 ⟨b, e⟩)
    simp only [List.count_cons, List.countP_cons, beq_iff_eq, Nat.cast_add, Finset.sum_add_distrib, ih,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, decide_eq_true_eq, h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_mul_count [Fintype α] (l : List α) (g : α → R) : ∑ a, g a * (l.count a : R) = (l.map g).sum := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.count_cons, mul_add, Finset.sum_add_distrib, ih, add_comm]

end Counting

/-- `cell` sends each time of the horizon to a cell that contains it. -/
def Cells.Picks {P : Mission V K R} (N : Cells C P) (cell : R → C) : Prop :=
  ∀ t, 0 ≤ t → t ≤ P.horizon → N.lower (cell t) ≤ t ∧ t ≤ N.upper (cell t)

theorem price_leg {P : Mission V K R} (hd : 0 ≤ P.durationMin) {N : Cells C P} {cell : R → C} (hc : N.Picks cell)
    {i j : Option V} (hij : i ≠ j) {t t' : R} (h : P.Leg i j t t') :
    N.kept i (cell t) j (cell t') ∧ N.price i (cell t) j (cell t') ≤ P.cost i j t (t' - t) := by
  have h1 := hc t h.start_nonneg (by linarith [h.durationMin_le, h.le_horizon])
  have h2 := hc t' (by linarith [h.durationMin_le, h.start_nonneg]) h.le_horizon
  have hk := N.safe_drop i _ j _ t t' hij h1.1 h1.2 h2.1 h2.2 h
  exact ⟨hk, N.price_le i _ j _ t t' hk h1.1 h1.2 h2.1 h2.2 h⟩

theorem legsFrom_kept {P : Mission V K R} (hd : 0 ≤ P.durationMin) {N : Cells C P} {cell : R → C} (hc : N.Picks cell)
    (p : List (V × R × R)) (e : R) : ∀ i t, P.ValidFrom i t p e → (p = [] → i ≠ none) →
      (∀ v, i = some v → v ∉ p.map Prod.fst) → (p.map Prod.fst).Nodup →
      (∀ a ∈ legsFrom cell i (cell t) p e, N.kept a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
      ((legsFrom cell i (cell t) p e).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum ≤ P.costFrom i t p e := by
  induction p with
  | nil =>
    intro i t h hi _ _
    have := price_leg hd hc (hi rfl) h
    simpa [legsFrom, Mission.costFrom] using this
  | cons s p ih =>
    intro i t h _ hi hn
    obtain ⟨h1, _, h3⟩ := h
    have hne : i ≠ some s.1 := fun e => hi _ e (by simp)
    have hn' := List.nodup_cons.1 hn
    have hl := price_leg hd hc hne h1
    have ht := ih (some s.1) s.2.2 h3 (by simp) (fun v e => by obtain rfl := Option.some.inj e; exact hn'.1) hn'.2
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hl.1
      · exact ht.1 a ha
    · exact add_le_add hl.2 ht.2

theorem validFrom_stay {P : Mission V K R} {p : List (V × R × R)} {e : R} (hd : 0 ≤ P.durationMin) :
    ∀ {i t}, P.ValidFrom i t p e → ∀ s ∈ p, P.Stay s.1 s.2.1 s.2.2 ∧ s.2.2 ≤ P.horizon ∧ 0 ≤ s.2.2 := by
  induction p with
  | nil => simp
  | cons s p ih =>
    intro i t h a ha
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.1 ha with rfl | ha
    · refine ⟨h2, ?_⟩
      cases p with
      | nil => exact ⟨by linarith [h3.durationMin_le, h3.le_horizon], h3.start_nonneg⟩
      | cons b p => exact ⟨by linarith [h3.1.durationMin_le, h3.1.le_horizon], h3.1.start_nonneg⟩
    · exact ih h3 a ha

/-- Every solution of the mission maps to a solution of the relaxation that costs no more. -/
theorem Mission.Solution.relax [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} (hT : 0 ≤ P.horizon)
    (hd : 0 ≤ P.durationMin) (N : Cells C P) (S : P.Solution) :
    ∃ z w u, CellRelaxation N z w u ∧ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' ≤ S.cost := by
  classical
  have : Nonempty C := ⟨(N.cover 0 le_rfl hT).choose⟩
  obtain ⟨cell, hc⟩ : ∃ cell, N.Picks cell := by
    choose! cell hc using N.cover
    exact ⟨cell, hc⟩
  let ℓ (k : K) := legs cell (S.launch k) (S.stops k) (S.finish k)
  let q (k : K) := stays cell (S.stops k)
  let v (k : K) := (S.stops k).map Prod.fst
  have visit (k : K) (j : V) : (ℓ k).countP (fun a => a.2.2.1 = some j) = (v k).count j := by
    simp only [ℓ, v]
    cases S.stops k with
    | nil => simp [legs]
    | cons s p => exact legsFrom_visit cell j (s :: p) _ _ _
  have visit_le (k : K) (j : V) : (v k).count j ≤ 1 := List.nodup_iff_count_le_one.1 (S.nodup k) j
  have count_le (k : K) (a) : (ℓ k).count a ≤ 1 := by
    obtain ⟨i, c, j, c'⟩ := a
    cases j with
    | some j =>
      refine le_trans ?_ (visit_le k j)
      rw [← visit]
      exact List.countP_mono_left fun b _ hb => by simp_all
    | none =>
      simp only [ℓ]
      cases S.stops k with
      | nil => simp [legs]
      | cons s p =>
        refine le_trans ?_ (legsFrom_back cell (s :: p) (S.finish k) none (cell (S.launch k))).le
        exact List.countP_mono_left fun b _ hb => by simp_all
  have stay_le (k : K) (b) : (q k).count b ≤ 1 := by
    refine le_trans ?_ (visit_le k b.1)
    simp only [q, v, stays, List.count, List.countP_map]
    refine List.countP_mono_left fun s _ hs => ?_
    simp only [Function.comp, beq_iff_eq] at hs ⊢
    rw [← hs]
  have binary {n : ℕ} (h : n ≤ 1) : (n : R) = 0 ∨ (n : R) = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> simp
  have mem_of {α : Type _} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : (l.count a : R) = 1) : a ∈ l := by
    refine List.count_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    simp [h0] at h
  have hx (k : K) (j : V) : ∑ c', ∑ i, ∑ c, ((ℓ k).count (i, c, some j, c') : R) = ((v k).count j : ℕ) := by
    rw [← visit]
    simp only [← Fintype.sum_prod_type']
    exact sum_count _ (fun p : C × Option V × C => (p.2.1, p.2.2, some j, p.1))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.2.2.1 = some j) (fun a => by simp [Prod.ext_iff])
  have hcost (k : K) : ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * ((ℓ k).count (i, c, j, c') : R) =
      ((ℓ k).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum := by
    rw [← sum_mul_count]
    simp only [Fintype.sum_prod_type]
  have hkept (k : K) : (∀ a ∈ ℓ k, N.kept a.1 a.2.1 a.2.2.1 a.2.2.2) ∧
      ((ℓ k).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum ≤
        P.tripCost (S.launch k) (S.stops k) (S.finish k) := by
    have hv := S.valid k
    have hn := S.nodup k
    simp only [ℓ]
    cases hs : S.stops k with
    | nil => simp [legs, Mission.tripCost]
    | cons s p =>
      rw [hs] at hv hn
      exact legsFrom_kept hd hc (s :: p) _ none _ (hv (by simp)) (by simp) (by simp) hn
  have pos_le (k : K) (i : V) : (v k).idxOf i + 1 ≤ Fintype.card V := by
    by_cases hi : i ∈ v k
    · exact (List.idxOf_lt_length_iff.2 hi).trans_le (S.nodup k).length_le_card
    · rw [List.idxOf_of_notMem hi]
      exact (List.nodup_cons.2 ⟨hi, S.nodup k⟩).length_le_card
  refine ⟨fun k i c j c' => (ℓ k).count (i, c, j, c'), fun k j c c' => (q k).count (j, c, c'),
    fun k i => (v k).idxOf i + 1, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun k i c j c' => binary (count_le k _)
  · exact fun k j c c' => binary (stay_le k _)
  · intro k i c c'
    refine Nat.cast_eq_zero.2 (List.count_eq_zero.2 fun h => ?_)
    rcases mem_legs cell h with ⟨h1, j, h2⟩ | ⟨j, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · simp_all
    · simp_all
    · obtain rfl : a = b := Option.some.inj (h1.symm.trans h2)
      have := idxOf_of_infix (S.nodup k) h3
      omega
  · intro j
    simp only [hx]
    obtain ⟨k, hk, hu⟩ := S.assigned j
    rw [Finset.sum_eq_single k (fun k' _ hne => by
      simpa [v, List.count_eq_zero] using fun x y hm => hne (hu k' (List.mem_map.2 ⟨_, hm, rfl⟩))) (by simp)]
    exact_mod_cast List.count_eq_one_of_mem (S.nodup k) hk
  · intro k
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : C × Option V × C => (none, p.1, p.2.1, p.2.2))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.1 = none) (fun a => by simp [Prod.ext_iff])]
    simp only [ℓ]
    cases S.stops k with
    | nil => simp [legs]
    | cons s p => simp [legs, legsFrom_launch]
  · intro k
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : C × Option V × C => (none, p.1, p.2.1, p.2.2))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.1 = none) (fun a => by simp [Prod.ext_iff]),
      sum_count (ℓ k) (fun p : C × Option V × C => (p.2.1, p.2.2, none, p.1))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.2.2.1 = none) (fun a => by simp [Prod.ext_iff])]
    simp only [ℓ]
    cases S.stops k with
    | nil => simp [legs]
    | cons s p => simp [legs, legsFrom_launch, legsFrom_back]
  · intro k j c
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : Option V × C => (p.1, p.2, some j, c))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.2.2 = (some j, c)) (fun a => by simp [Prod.ext_iff]),
      sum_count (q k) (fun c' => (j, c, c'))
      (fun _ _ h => by simp_all) (fun b => (b.1, b.2.1) = (j, c)) (fun b => by simp [Prod.ext_iff])]
    simp only [ℓ, q]
    cases S.stops k with
    | nil => simp [legs, stays]
    | cons s p => exact congrArg _ (legsFrom_arrive cell j c (s :: p) _ _ _)
  · intro k j c'
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : Option V × C => (some j, c', p.1, p.2))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => (a.1, a.2.1) = (some j, c')) (fun a => by simp [Prod.ext_iff]),
      sum_count (q k) (fun c => (j, c, c'))
      (fun _ _ h => by simp_all) (fun b => (b.1, b.2.2) = (j, c')) (fun b => by simp [Prod.ext_iff])]
    simp only [ℓ, q]
    cases S.stops k with
    | nil => simp [legs, stays]
    | cons s p =>
      have := legsFrom_depart cell j c' (s :: p) (S.finish k) none (cell (S.launch k))
      simp only [reduceCtorEq, false_and, ite_false, add_zero] at this
      exact congrArg _ this.symm
  · intro k i j _
    have hsum : ∑ c, ∑ c', ((ℓ k).count (some i, c, some j, c') : R) =
        ((ℓ k).countP fun a => a.1 = some i ∧ a.2.2.1 = some j : ℕ) := by
      simp only [← Fintype.sum_prod_type']
      exact sum_count _ (fun p : C × C => (some i, p.1, some j, p.2)) (fun _ _ h => by simp_all [Prod.ext_iff])
        (fun a => a.1 = some i ∧ a.2.2.1 = some j) (fun a => by simp [Prod.ext_iff])
    have hle : ((ℓ k).countP fun a => a.1 = some i ∧ a.2.2.1 = some j) ≤ 1 := by
      refine le_trans (List.countP_mono_left fun b _ hb => ?_) ((visit k j).le.trans (visit_le k j))
      simp_all
    have hi : ((v k).idxOf i + 1 : R) ≤ Fintype.card V := by exact_mod_cast pos_le k i
    rw [hsum]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
    · rw [h0]
      have : (0 : R) ≤ (v k).idxOf j := Nat.cast_nonneg _
      push_cast
      linarith
    · obtain ⟨a, ha, h2⟩ := List.countP_pos_iff.1 (h1 ▸ Nat.one_pos)
      simp only [decide_eq_true_eq] at h2
      rcases mem_legs cell ha with ⟨h3, _⟩ | ⟨_, _, h3⟩ | ⟨i', j', h3, h4, h5⟩
      · simp [h2.1] at h3
      · simp [h2.2] at h3
      · obtain rfl : i = i' := Option.some.inj (h2.1.symm.trans h3)
        obtain rfl : j = j' := Option.some.inj (h2.2.symm.trans h4)
        rw [h1, idxOf_of_infix (S.nodup k) h5]
        push_cast
        linarith
  · exact fun k i c j c' h => (hkept k).1 _ (mem_of h)
  · intro k j c c' h
    obtain ⟨s, hs, e⟩ := List.mem_map.1 (mem_of h)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨h1, h2, h3⟩ := validFrom_stay hd (S.valid k (List.ne_nil_of_mem hs)) s hs
    have ha := hc _ h1.arrival_nonneg h1.le_horizon
    have hb := hc _ h3 h2
    exact ⟨s.2.1, s.2.2, ha.1, ha.2, hb.1, hb.2, h1⟩
  · intro k
    simp only [hx]
    rw [sum_mul_count]
    exact S.capacity k
  · intro k
    simp only [hcost]
    exact (WithTop.coe_le_coe.2 (hkept k).2).trans (S.budget k)
  · intro k i
    simp
  · exact fun k i => by exact_mod_cast pos_le k i
  · simp only [hcost]
    exact Finset.sum_le_sum fun k _ => (hkept k).2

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
