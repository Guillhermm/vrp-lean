import VrpLean.Mission
import Mathlib.Data.Fintype.Card

/-!
# Plans over cells

A plan gives each craft its stops in order, with a cell for each arrival and departure. `CellPlan.relax` and
`CellRelaxation.exists_plan` say that the feasible points of the relaxation and the plans correspond, at equal cost.
-/

namespace VRP

variable {V C K R : Type*}

/-- The transfer pairs used from body `i` and departure cell `c` on, with the stops `(target, arrival cell, departure
cell)` in order and the return to the depot in cell `e`. -/
def legsFrom (i : Option V) (c : C) : List (V × C × C) → C → List (Option V × C × Option V × C)
  | [], e => [(i, c, none, e)]
  | (v, a, b) :: p, e => (i, c, some v, a) :: legsFrom (some v) b p e

/-- The transfer pairs of a whole trip, none if the craft stays at the depot. -/
def legs (c : C) (p : List (V × C × C)) (e : C) : List (Option V × C × Option V × C) :=
  match p with
  | [] => []
  | s :: p => legsFrom none c (s :: p) e

section Path

theorem legsFrom_arrive [DecidableEq V] [DecidableEq C] (j : V) (d : C) (p : List (V × C × C)) (e : C) : ∀ i c,
    (legsFrom i c p e).countP (fun a => a.2.2 = (some j, d)) =
      p.countP (fun b => (b.1, b.2.1) = (j, d)) := by
  induction p with
  | nil => intro i c; simp [legsFrom]
  | cons s p ih => intro i c; simp [legsFrom, List.countP_cons, ih]

theorem legsFrom_depart [DecidableEq V] [DecidableEq C] (j : V) (d : C) (p : List (V × C × C)) (e : C) : ∀ i c,
    (legsFrom i c p e).countP (fun a => (a.1, a.2.1) = (some j, d)) =
      p.countP (fun b => (b.1, b.2.2) = (j, d)) + if i = some j ∧ c = d then 1 else 0 := by
  induction p with
  | nil => intro i c; simp [legsFrom, List.countP_cons]
  | cons s p ih =>
    intro i c
    rw [show legsFrom i c (s :: p) e = (i, c, some s.1, s.2.1) :: legsFrom (some s.1) s.2.2 p e
      from rfl, List.countP_cons,
      List.countP_cons, ih]
    simp

theorem legsFrom_launch (p : List (V × C × C)) (e : C) : ∀ i c,
    (legsFrom i c p e).countP (fun a => a.1 = none) = if i = none then 1 else 0 := by
  induction p with
  | nil => intro i c; simp [legsFrom, List.countP_cons]
  | cons s p ih => intro i c; simp [legsFrom, List.countP_cons, ih]

theorem legsFrom_back (p : List (V × C × C)) (e : C) : ∀ i c,
    (legsFrom i c p e).countP (fun a => a.2.2.1 = none) = 1 := by
  induction p with
  | nil => intro i c; simp [legsFrom]
  | cons s p ih => intro i c; simp [legsFrom, ih]

theorem legsFrom_visit [DecidableEq V] (j : V) (p : List (V × C × C)) (e : C) : ∀ i c,
    (legsFrom i c p e).countP (fun a => a.2.2.1 = some j) = (p.map Prod.fst).count j := by
  induction p with
  | nil => intro i c; simp [legsFrom]
  | cons s p ih => intro i c; simp [legsFrom, List.countP_cons, List.count_cons, ih]

theorem mem_legsFrom_some {a : Option V × C × Option V × C} (p : List (V × C × C)) (e : C) : ∀ v c,
    a ∈ legsFrom (some v) c p e →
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
theorem mem_legs {a : Option V × C × Option V × C} {t : C} {p : List (V × C × C)} {e : C} (h : a ∈ legs t p e) :
    (a.1 = none ∧ ∃ j, a.2.2.1 = some j) ∨ (∃ i, a.1 = some i ∧ a.2.2.1 = none) ∨
      ∃ i j, a.1 = some i ∧ a.2.2.1 = some j ∧ [i, j] <:+: p.map Prod.fst := by
  cases p with
  | nil => simp [legs] at h
  | cons s p =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨rfl, s.1, rfl⟩
    · obtain ⟨i, hi, ⟨h1, _⟩ | ⟨j, h1, h2⟩⟩ := mem_legsFrom_some p e _ _ h
      · exact .inr (.inl ⟨i, hi, h1⟩)
      · exact .inr (.inr ⟨i, j, hi, h1, h2⟩)

end Path

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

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

/-- One list of stops per craft, with cells instead of times, that satisfies what the relaxation asks. -/
structure CellPlan {P : Mission V K R} (N : Cells C P) where
  launch : K → C
  stops : K → List (V × C × C)
  finish : K → C
  nodup : ∀ k, ((stops k).map Prod.fst).Nodup
  assigned : ∀ j, ∃! k, j ∈ (stops k).map Prod.fst
  capacity : ∀ k, (((stops k).map Prod.fst).map P.demand).sum ≤ P.capacity k
  kept : ∀ k, ∀ a ∈ legs (launch k) (stops k) (finish k), N.kept a.1 a.2.1 a.2.2.1 a.2.2.2
  stay : ∀ k, ∀ s ∈ stops k, ∃ θ σ, N.lower s.2.1 ≤ θ ∧ θ ≤ N.upper s.2.1 ∧ N.lower s.2.2 ≤ σ ∧ σ ≤ N.upper s.2.2 ∧
    P.Stay s.1 θ σ
  budget : ∀ k, ((((legs (launch k) (stops k) (finish k)).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum : R) :
    WithTop R) ≤ P.budget k

/-- The sum of the prices of the pairs used. -/
def CellPlan.cost [Fintype K] {P : Mission V K R} {N : Cells C P} (Q : CellPlan N) : R :=
  ∑ k, ((legs (Q.launch k) (Q.stops k) (Q.finish k)).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum

/-- Every plan is a solution of the relaxation, at the same cost. -/
theorem CellPlan.relax [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} {N : Cells C P} (Q : CellPlan N) :
    ∃ z w u, CellRelaxation N z w u ∧ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' = Q.cost := by
  classical
  let ℓ (k : K) := legs (Q.launch k) (Q.stops k) (Q.finish k)
  let q (k : K) := Q.stops k
  let v (k : K) := (Q.stops k).map Prod.fst
  have visit (k : K) (j : V) : (ℓ k).countP (fun a => a.2.2.1 = some j) = (v k).count j := by
    simp only [ℓ, v]
    cases Q.stops k with
    | nil => simp [legs]
    | cons s p => exact legsFrom_visit j (s :: p) _ _ _
  have visit_le (k : K) (j : V) : (v k).count j ≤ 1 := List.nodup_iff_count_le_one.1 (Q.nodup k) j
  have count_le (k : K) (a) : (ℓ k).count a ≤ 1 := by
    obtain ⟨i, c, j, c'⟩ := a
    cases j with
    | some j =>
      refine le_trans ?_ (visit_le k j)
      rw [← visit]
      exact List.countP_mono_left fun b _ hb => by simp_all
    | none =>
      simp only [ℓ]
      cases Q.stops k with
      | nil => simp [legs]
      | cons s p =>
        refine le_trans ?_ (legsFrom_back (s :: p) (Q.finish k) none (Q.launch k)).le
        exact List.countP_mono_left fun b _ hb => by simp_all
  have stay_le (k : K) (b) : (q k).count b ≤ 1 := by
    refine le_trans ?_ (visit_le k b.1)
    simp only [q, v, List.count, List.countP_map]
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
  have pos_le (k : K) (i : V) : (v k).idxOf i + 1 ≤ Fintype.card V := by
    by_cases hi : i ∈ v k
    · exact (List.idxOf_lt_length_iff.2 hi).trans_le (Q.nodup k).length_le_card
    · rw [List.idxOf_of_notMem hi]
      exact (List.nodup_cons.2 ⟨hi, Q.nodup k⟩).length_le_card
  refine ⟨fun k i c j c' => (ℓ k).count (i, c, j, c'), fun k j c c' => (q k).count (j, c, c'),
    fun k i => (v k).idxOf i + 1, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun k i c j c' => binary (count_le k _)
  · exact fun k j c c' => binary (stay_le k _)
  · intro k i c c'
    refine Nat.cast_eq_zero.2 (List.count_eq_zero.2 fun h => ?_)
    rcases mem_legs h with ⟨h1, j, h2⟩ | ⟨j, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
    · simp_all
    · simp_all
    · obtain rfl : a = b := Option.some.inj (h1.symm.trans h2)
      have := idxOf_of_infix (Q.nodup k) h3
      omega
  · intro j
    simp only [hx]
    obtain ⟨k, hk, hu⟩ := Q.assigned j
    rw [Finset.sum_eq_single k (fun k' _ hne => by
      simpa [v, List.count_eq_zero] using fun x y hm => hne (hu k' (List.mem_map.2 ⟨_, hm, rfl⟩))) (by simp)]
    exact_mod_cast List.count_eq_one_of_mem (Q.nodup k) hk
  · intro k
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : C × Option V × C => (none, p.1, p.2.1, p.2.2))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.1 = none) (fun a => by simp [Prod.ext_iff])]
    simp only [ℓ]
    cases Q.stops k with
    | nil => simp [legs]
    | cons s p => simp [legs, legsFrom_launch]
  · intro k
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : C × Option V × C => (none, p.1, p.2.1, p.2.2))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.1 = none) (fun a => by simp [Prod.ext_iff]),
      sum_count (ℓ k) (fun p : C × Option V × C => (p.2.1, p.2.2, none, p.1))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.2.2.1 = none) (fun a => by simp [Prod.ext_iff])]
    simp only [ℓ]
    cases Q.stops k with
    | nil => simp [legs]
    | cons s p => simp [legs, legsFrom_launch, legsFrom_back]
  · intro k j c
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : Option V × C => (p.1, p.2, some j, c))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.2.2 = (some j, c)) (fun a => by simp [Prod.ext_iff]),
      sum_count (q k) (fun c' => (j, c, c'))
      (fun _ _ h => by simp_all) (fun b => (b.1, b.2.1) = (j, c)) (fun b => by simp [Prod.ext_iff])]
    simp only [ℓ, q]
    cases Q.stops k with
    | nil => simp [legs]
    | cons s p => exact congrArg _ (legsFrom_arrive j c (s :: p) _ _ _)
  · intro k j c'
    simp only [← Fintype.sum_prod_type']
    rw [sum_count (ℓ k) (fun p : Option V × C => (some j, c', p.1, p.2))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => (a.1, a.2.1) = (some j, c')) (fun a => by simp [Prod.ext_iff]),
      sum_count (q k) (fun c => (j, c, c'))
      (fun _ _ h => by simp_all) (fun b => (b.1, b.2.2) = (j, c')) (fun b => by simp [Prod.ext_iff])]
    simp only [ℓ, q]
    cases Q.stops k with
    | nil => simp [legs]
    | cons s p =>
      have := legsFrom_depart j c' (s :: p) (Q.finish k) none (Q.launch k)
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
      rcases mem_legs ha with ⟨h3, _⟩ | ⟨_, _, h3⟩ | ⟨i', j', h3, h4, h5⟩
      · simp [h2.1] at h3
      · simp [h2.2] at h3
      · obtain rfl : i = i' := Option.some.inj (h2.1.symm.trans h3)
        obtain rfl : j = j' := Option.some.inj (h2.2.symm.trans h4)
        rw [h1, idxOf_of_infix (Q.nodup k) h5]
        push_cast
        linarith
  · exact fun k i c j c' h => Q.kept k _ (mem_of h)
  · exact fun k j c c' h => Q.stay k _ (mem_of h)
  · intro k
    simp only [hx]
    rw [sum_mul_count]
    exact Q.capacity k
  · intro k
    simp only [hcost]
    exact Q.budget k
  · intro k i
    simp
  · exact fun k i => by exact_mod_cast pos_le k i
  · simp only [hcost]
    rfl

/-- The transfers after a visit, read off the list of stops. -/
theorem mem_legsFrom_iff {a : Option V × C × Option V × C} (p : List (V × C × C)) (e : C) : ∀ v x b,
    a ∈ legsFrom (some v) b p e ↔
      (∃ i x' c j c' b', a = (some i, c, some j, c') ∧ [(i, x', c), (j, c', b')] <:+: (v, x, b) :: p) ∨
        ∃ i x' c s, a = (some i, c, none, e) ∧ (v, x, b) :: p = s ++ [(i, x', c)] := by
  induction p with
  | nil =>
    intro v x b
    rw [legsFrom, List.mem_singleton]
    constructor
    · rintro rfl
      exact .inr ⟨v, x, b, [], rfl, rfl⟩
    · rintro (⟨i, x', c, j, c', b', _, h⟩ | ⟨i, x', c, s, rfl, h⟩)
      · exact absurd h.length_le (by simp)
      · obtain ⟨rfl, h⟩ := List.append_eq_singleton_iff.1 h.symm |>.resolve_right (by simp)
        simp_all
  | cons s p ih =>
    intro v x b
    obtain ⟨w, y, d⟩ := s
    rw [legsFrom, List.mem_cons, ih w y d]
    constructor
    · rintro (rfl | ⟨i, x', c, j, c', b', rfl, h⟩ | ⟨i, x', c, s, rfl, h⟩)
      · exact .inl ⟨v, x, b, w, y, d, rfl, [], p, by simp⟩
      · exact .inl ⟨i, x', c, j, c', b', rfl, h.trans (List.suffix_cons _ _).isInfix⟩
      · exact .inr ⟨i, x', c, (v, x, b) :: s, rfl, by rw [h, List.cons_append]⟩
    · rintro (⟨i, x', c, j, c', b', rfl, h⟩ | ⟨i, x', c, s, rfl, h⟩)
      · rcases List.infix_cons_iff.1 h with h | h
        · simp only [List.cons_prefix_cons, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, _⟩ := h
          exact .inl rfl
        · exact .inr (.inl ⟨i, x', c, j, c', b', rfl, h⟩)
      · cases s with
        | nil => simp at h
        | cons s₀ s =>
          rw [List.cons_append, List.cons.injEq] at h
          exact .inr (.inr ⟨i, x', c, s, rfl, h.2⟩)

/-- The pairs that a path uses are those of its list of stops. -/
theorem IsPath.mem_legs_iff {z : Option V → C → Option V → C → R} {w : V → C → C → R} {c₀ c₁ : C} {p : List (V × C × C)}
    (h : IsPath z w c₀ p c₁) (i : Option V) (c : C) (j : Option V) (c' : C) :
    z i c j c' = 1 ↔ (i, c, j, c') ∈ legs c₀ p c₁ := by
  obtain ⟨⟨v, x, b⟩, t, rfl⟩ := List.exists_cons_of_ne_nil h.nonempty
  rw [legs, legsFrom, List.mem_cons, mem_legsFrom_iff t c₁ v x b]
  cases i with
  | none =>
    cases j with
    | none => simp [h.no_direct]
    | some j =>
      rw [h.launch]
      constructor
      · rintro ⟨rfl, b', t', e⟩
        simp only [List.cons.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
        exact .inl rfl
      · rintro (e | ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩)
        · simp only [Prod.mk.injEq, Option.some.injEq, true_and] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨rfl, b, t, rfl⟩
        · simp at e
        · simp at e
  | some i =>
    cases j with
    | none =>
      rw [h.back]
      constructor
      · rintro ⟨rfl, s, a, e⟩
        exact .inr (.inr ⟨i, a, c, s, rfl, e⟩)
      · rintro (e | ⟨_, _, _, _, _, _, e, _⟩ | ⟨i', a, d, s, e, e'⟩)
        · simp at e
        · simp at e
        · simp only [Prod.mk.injEq, Option.some.injEq, true_and] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨rfl, s, a, e'⟩
    | some j =>
      rw [h.transfer]
      constructor
      · rintro ⟨a, b', e⟩
        exact .inr (.inl ⟨i, a, c, j, c', b', rfl, e⟩)
      · rintro (e | ⟨i', a, d, j', d', b', e, e'⟩ | ⟨_, _, _, _, e, _⟩)
        · simp at e
        · simp only [Prod.mk.injEq, Option.some.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          exact ⟨a, b', e'⟩
        · simp at e

theorem legs_visit [DecidableEq V] (j : V) (c : C) (p : List (V × C × C)) (e : C) :
    (legs c p e).countP (fun a => a.2.2.1 = some j) = (p.map Prod.fst).count j := by
  cases p with
  | nil => simp [legs]
  | cons s p => exact legsFrom_visit j (s :: p) _ _ _

/-- A trip uses each pair at most once. -/
theorem legs_count_le [DecidableEq V] [DecidableEq C] {p : List (V × C × C)} (hp : (p.map Prod.fst).Nodup) (c e : C)
    (a : Option V × C × Option V × C) : (legs c p e).count a ≤ 1 := by
  obtain ⟨i, d, j, d'⟩ := a
  cases j with
  | some j =>
    refine le_trans ?_ (List.nodup_iff_count_le_one.1 hp j)
    rw [← legs_visit j c p e]
    exact List.countP_mono_left fun b _ hb => by simp_all
  | none =>
    cases p with
    | nil => simp [legs]
    | cons s p =>
      refine le_trans ?_ (legsFrom_back (s :: p) e none c).le
      exact List.countP_mono_left fun b _ hb => by simp_all

theorem CellFlow.exists_stops [DecidableEq V] [DecidableEq C] [Nonempty C] [Fintype V] [Fintype C] [Fintype K]
    {z : K → Option V → C → Option V → C → R} {w : K → V → C → C → R} {u : K → V → R} (h : CellFlow z w u) (k : K) :
    ∃ c p e, (p.map Prod.fst).Nodup ∧ (∀ i c₀ j c', z k i c₀ j c' = ((legs c p e).count (i, c₀, j, c') : ℕ)) ∧
      ∀ j a b, w k j a b = 1 ↔ (j, a, b) ∈ p := by
  rcases h.shape k with ⟨h1, h2⟩ | ⟨c, p, e, hp⟩
  · obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨c, [], c, by simp, by simp [legs, h1], by simp [h2]⟩
  · refine ⟨c, p, e, hp.nodup, fun i c₀ j c' => ?_, hp.stay⟩
    by_cases hm : (i, c₀, j, c') ∈ legs c p e
    · rw [(hp.mem_legs_iff i c₀ j c').2 hm,
        le_antisymm (legs_count_le hp.nodup c e _) (List.count_pos_iff.2 hm), Nat.cast_one]
    · rw [List.count_eq_zero.2 hm, Nat.cast_zero]
      exact (h.z_binary k i c₀ j c').resolve_right fun h1 => hm ((hp.mem_legs_iff i c₀ j c').1 h1)

/-- Every solution of the relaxation is a plan, at the same cost. -/
theorem CellRelaxation.exists_plan [Nonempty C] [Fintype V] [Fintype C] [Fintype K] {P : Mission V K R} {N : Cells C P}
    {z : K → Option V → C → Option V → C → R} {w : K → V → C → C → R} {u : K → V → R} (h : CellRelaxation N z w u) :
    ∃ Q : CellPlan N, Q.cost = ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' := by
  classical
  choose c p e hn hz hw using h.toCellFlow.exists_stops
  have hx (k : K) (j : V) : ∑ c', ∑ i, ∑ c, z k i c (some j) c' = (((p k).map Prod.fst).count j : ℕ) := by
    rw [← legs_visit j (c k) (p k) (e k)]
    simp only [hz, ← Fintype.sum_prod_type']
    exact sum_count _ (fun p : C × Option V × C => (p.2.1, p.2.2, some j, p.1))
      (fun _ _ h => by simp_all [Prod.ext_iff]) (fun a => a.2.2.1 = some j) (fun a => by simp [Prod.ext_iff])
  have hcost (k : K) : ((legs (c k) (p k) (e k)).map fun a => N.price a.1 a.2.1 a.2.2.1 a.2.2.2).sum =
      ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c' := by
    rw [← sum_mul_count]
    simp only [Fintype.sum_prod_type, hz]
  have once (k : K) (j : V) : ((((p k).map Prod.fst).count j : ℕ) : R) = 0 ∨
      ((((p k).map Prod.fst).count j : ℕ) : R) = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (List.nodup_iff_count_le_one.1 (hn k) j) with h | h <;> simp [h]
  have visit (j : V) : ∑ k, ((((p k).map Prod.fst).count j : ℕ) : R) = 1 := by
    rw [← h.visit j]
    exact Finset.sum_congr rfl fun k _ => (hx k j).symm
  have one_iff (k : K) (j : V) : ((((p k).map Prod.fst).count j : ℕ) : R) = 1 ↔ j ∈ (p k).map Prod.fst := by
    constructor
    · intro h1
      by_contra hj
      simp [List.count_eq_zero.2 hj] at h1
    · intro hj
      exact_mod_cast List.count_eq_one_of_mem (hn k) hj
  refine ⟨⟨c, p, e, hn, fun j => ?_, fun k => ?_, fun k a ha => ?_, fun k s hs => ?_, fun k => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := exists₁ (fun k => once k j) (visit j).ge
    exact ⟨k, (one_iff k j).1 hk, fun k' hk' =>
      eq_of_sum_le_one (f := fun k => ((((p k).map Prod.fst).count j : ℕ) : R)) (fun k => once k j) (visit j).le
        ((one_iff k' j).2 hk') hk⟩
  · rw [← sum_mul_count]
    simp only [← hx]
    exact h.capacity k
  · refine h.kept k _ _ _ _ ?_
    rw [hz, le_antisymm (legs_count_le (hn k) _ _ _) (List.count_pos_iff.2 ha), Nat.cast_one]
  · exact h.stay k _ _ _ ((hw k _ _ _).2 hs)
  · rw [hcost]
    exact h.budget k
  · exact Finset.sum_congr rfl fun k _ => hcost k

end VRP
