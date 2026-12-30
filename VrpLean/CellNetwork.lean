import VrpLean.Model
import Mathlib.Data.Fintype.Option

/-!
# The cell network of the interplanetary relaxation

Time is cut into cells `C`. The bodies are the depot `none` and the targets `some j`. For each craft `k`,
`z k i c j c'` is the transfer that leaves `i` in cell `c` and reaches `j` in cell `c'`, and `w k j c c'` is the stay
at target `j` from the arrival cell `c` to the departure cell `c'`. A pair that is not in the network has value zero.

`CellFlow.shape` is the lemma "Shape of solutions": the pairs a craft uses are none at all or one path from the depot
to the depot that visits each target at most once.
-/

namespace VRP

open Relation

variable {V C K R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The rows of the relaxation that shape its solutions. Capacity, budget and the bounds on `u` are not needed here. -/
structure CellFlow [Fintype V] [Fintype C] [Fintype K] (z : K → Option V → C → Option V → C → R)
    (w : K → V → C → C → R) (u : K → V → R) : Prop where
  z_binary : ∀ k i c j c', z k i c j c' = 0 ∨ z k i c j c' = 1
  w_binary : ∀ k j c c', w k j c c' = 0 ∨ w k j c c' = 1
  no_loop : ∀ k i c c', z k i c i c' = 0
  /-- (R1) -/
  visit : ∀ j, ∑ k, ∑ c', ∑ i, ∑ c, z k i c (some j) c' = 1
  /-- (R2) -/
  launch : ∀ k, ∑ c, ∑ j, ∑ c', z k none c j c' ≤ 1
  /-- (R3) -/
  back : ∀ k, ∑ c', ∑ i, ∑ c, z k i c none c' = ∑ c, ∑ j, ∑ c', z k none c j c'
  /-- (R4) -/
  arrive : ∀ k j c, ∑ i, ∑ c₀, z k i c₀ (some j) c = ∑ c', w k j c c'
  /-- (R5) -/
  depart : ∀ k j c', ∑ c, w k j c c' = ∑ i, ∑ c₁, z k (some j) c' i c₁
  /-- (R8) -/
  mtz : ∀ k i j, i ≠ j →
    u k i - u k j + (Fintype.card V + 1) * (∑ c, ∑ c', z k (some i) c (some j) c') ≤ Fintype.card V

section Sums

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem binary_nonneg {a : R} (h : a = 0 ∨ a = 1) : 0 ≤ a := by
  rcases h with rfl | rfl <;> simp

theorem one_le_sum₂ {f : α → β → R} (hf : ∀ a b, f a b = 0 ∨ f a b = 1) {a : α} {b : β} (h : f a b = 1) :
    1 ≤ ∑ a, ∑ b, f a b :=
  calc 1 = f a b := h.symm
    _ ≤ ∑ b, f a b := Finset.single_le_sum (fun b _ => binary_nonneg (hf a b)) (Finset.mem_univ b)
    _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, f a b)
      (fun a _ => Finset.sum_nonneg fun b _ => binary_nonneg (hf a b)) (Finset.mem_univ a)

theorem unique₂ {f : α → β → R} (hf : ∀ a b, f a b = 0 ∨ f a b = 1) (h : ∑ a, ∑ b, f a b ≤ 1) {a a' : α} {b b' : β}
    (h1 : f a b = 1) (h2 : f a' b' = 1) : a = a' ∧ b = b' := by
  rw [← Fintype.sum_prod_type'] at h
  exact Prod.mk.inj (eq_of_sum_le_one (f := fun p : α × β => f p.1 p.2) (fun p => hf p.1 p.2) h
    (a := (a, b)) (b := (a', b')) h1 h2)

theorem unique₃ {f : α → β → γ → R} (hf : ∀ a b c, f a b c = 0 ∨ f a b c = 1) (h : ∑ a, ∑ b, ∑ c, f a b c ≤ 1)
    {a a' : α} {b b' : β} {c c' : γ} (h1 : f a b c = 1) (h2 : f a' b' c' = 1) : a = a' ∧ b = b' ∧ c = c' := by
  simp only [← Fintype.sum_prod_type'] at h
  have := eq_of_sum_le_one (f := fun p : α × β × γ => f p.1 p.2.1 p.2.2) (fun p => hf _ _ _) (by
    simpa only [Fintype.sum_prod_type] using h) (a := (a, b, c)) (b := (a', b', c')) h1 h2
  simpa using this

theorem exists₁ {f : α → R} (hf : ∀ a, f a = 0 ∨ f a = 1) (h : 1 ≤ ∑ a, f a) : ∃ a, f a = 1 := by
  by_contra hn
  push Not at hn
  rw [Finset.sum_eq_zero fun a _ => (hf a).resolve_right (hn a)] at h
  linarith [zero_lt_one (α := R)]

theorem exists₂ {f : α → β → R} (hf : ∀ a b, f a b = 0 ∨ f a b = 1) (h : 1 ≤ ∑ a, ∑ b, f a b) :
    ∃ a b, f a b = 1 := by
  rw [← Fintype.sum_prod_type'] at h
  obtain ⟨p, hp⟩ := exists₁ (fun p => hf p.1 p.2) h
  exact ⟨p.1, p.2, hp⟩

theorem one_le_sum₁ {f : α → R} (hf : ∀ a, f a = 0 ∨ f a = 1) {a : α} (h : f a = 1) : 1 ≤ ∑ a, f a :=
  h ▸ Finset.single_le_sum (fun b _ => binary_nonneg (hf b)) (Finset.mem_univ a)

end Sums

namespace CellFlow

variable [Fintype V] [Fintype C] [Fintype K] {z : K → Option V → C → Option V → C → R} {w : K → V → C → C → R}
  {u : K → V → R}

theorem stay_le_one (h : CellFlow z w u) (k : K) (j : V) : ∑ c, ∑ c', w k j c c' ≤ 1 := by
  have h1 := h.visit j
  simp only [h.arrive] at h1
  rw [← h1]
  exact Finset.single_le_sum (f := fun k => ∑ c, ∑ c', w k j c c')
    (fun k _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun c' _ => binary_nonneg (h.w_binary k j c c'))
    (Finset.mem_univ k)

/-- A craft stays at a target at most once. -/
theorem stay_unique (h : CellFlow z w u) {k : K} {j : V} {c c' d d' : C} (h1 : w k j c c' = 1)
    (h2 : w k j d d' = 1) : c = d ∧ c' = d' :=
  unique₂ (h.w_binary k j) (h.stay_le_one k j) h1 h2

theorem arrive_unique (h : CellFlow z w u) {k : K} {j : V} {c d d' : C} {i i' : Option V}
    (h1 : z k i d (some j) c = 1) (h2 : z k i' d' (some j) c = 1) : i = i' ∧ d = d' := by
  refine unique₂ (f := fun i d => z k i d (some j) c) (fun _ _ => h.z_binary _ _ _ _ _) ?_ h1 h2
  rw [h.arrive]
  exact (Finset.single_le_sum (f := fun c => ∑ c', w k j c c')
    (fun c _ => Finset.sum_nonneg fun c' _ => binary_nonneg (h.w_binary k j c c')) (Finset.mem_univ c)).trans
    (h.stay_le_one k j)

theorem depart_unique (h : CellFlow z w u) {k : K} {i : V} {c d d' : C} {j j' : Option V}
    (h1 : z k (some i) c j d = 1) (h2 : z k (some i) c j' d' = 1) : j = j' ∧ d = d' := by
  refine unique₂ (f := fun j d => z k (some i) c j d) (fun _ _ => h.z_binary _ _ _ _ _) ?_ h1 h2
  rw [← h.depart]
  refine le_trans ?_ (h.stay_le_one k i)
  exact Finset.sum_le_sum fun a _ =>
    Finset.single_le_sum (fun c' _ => binary_nonneg (h.w_binary k i a c')) (Finset.mem_univ c)

theorem exists_stay_of_arrive (h : CellFlow z w u) {k : K} {i : Option V} {j : V} {c c' : C}
    (h1 : z k i c (some j) c' = 1) : ∃ b, w k j c' b = 1 := by
  refine exists₁ (h.w_binary k j c') ?_
  rw [← h.arrive]
  exact one_le_sum₂ (f := fun i c => z k i c (some j) c') (fun _ _ => h.z_binary _ _ _ _ _) h1

theorem exists_stay_of_depart (h : CellFlow z w u) {k : K} {i : V} {j : Option V} {c c' : C}
    (h1 : z k (some i) c j c' = 1) : ∃ a, w k i a c = 1 := by
  refine exists₁ (fun a => h.w_binary k i a c) ?_
  rw [h.depart]
  exact one_le_sum₂ (f := fun j c' => z k (some i) c j c') (fun _ _ => h.z_binary _ _ _ _ _) h1

theorem exists_arrive (h : CellFlow z w u) {k : K} {j : V} {c c' : C} (h1 : w k j c c' = 1) :
    ∃ i d, z k i d (some j) c = 1 := by
  refine exists₂ (f := fun i d => z k i d (some j) c) (fun _ _ => h.z_binary _ _ _ _ _) ?_
  rw [h.arrive]
  exact one_le_sum₁ (h.w_binary k j c) h1

theorem exists_depart (h : CellFlow z w u) {k : K} {j : V} {c c' : C} (h1 : w k j c c' = 1) :
    ∃ i d, z k (some j) c' i d = 1 := by
  refine exists₂ (f := fun i d => z k (some j) c' i d) (fun _ _ => h.z_binary _ _ _ _ _) ?_
  rw [← h.depart]
  exact one_le_sum₁ (fun c => h.w_binary k j c c') h1

theorem potential (h : CellFlow z w u) {k : K} {i j : V} {c c' : C} (h1 : z k (some i) c (some j) c' = 1) :
    u k i < u k j := by
  have hij : i ≠ j := by
    rintro rfl
    simp [h.no_loop] at h1
  have h2 := h.mtz k i j hij
  have h3 := one_le_sum₂ (f := fun c c' => z k (some i) c (some j) c') (fun _ _ => h.z_binary _ _ _ _ _) h1
  have h4 : (0 : R) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith

end CellFlow

/-- The pairs used by one craft are those of the path that leaves the depot in cell `c₀`, makes the visits `p`
(target, arrival cell, departure cell) in order, and returns to the depot in cell `c₁`. -/
structure IsPath (z : Option V → C → Option V → C → R) (w : V → C → C → R) (c₀ : C) (p : List (V × C × C)) (c₁ : C) :
    Prop where
  nonempty : p ≠ []
  nodup : (p.map Prod.fst).Nodup
  stay : ∀ j c c', w j c c' = 1 ↔ (j, c, c') ∈ p
  transfer : ∀ i c j c', z (some i) c (some j) c' = 1 ↔ ∃ a b, [(i, a, c), (j, c', b)] <:+: p
  launch : ∀ c j c', z none c (some j) c' = 1 ↔ c = c₀ ∧ ∃ b t, p = (j, c', b) :: t
  back : ∀ i c c', z (some i) c none c' = 1 ↔ c' = c₁ ∧ ∃ s a, p = s ++ [(i, a, c)]
  no_direct : ∀ c c', z none c none c' = 0

/-- Shape of solutions: each craft uses no pair at all or exactly the pairs of one path. -/
theorem CellFlow.shape [Fintype V] [Fintype C] [Fintype K] {z : K → Option V → C → Option V → C → R}
    {w : K → V → C → C → R} {u : K → V → R} (h : CellFlow z w u) (k : K) :
    ((∀ i c j c', z k i c j c' = 0) ∧ ∀ j c c', w k j c c' = 0) ∨ ∃ c₀ p c₁, IsPath (z k) (w k) c₀ p c₁ := by
  classical
  let Visit := {b : V × C × C // w k b.1 b.2.1 b.2.2 = 1}
  let E (a b : Visit) : Prop := z k (some a.1.1) a.1.2.2 (some b.1.1) b.1.2.1 = 1
  have ext {a b : Visit} (hab : a.1.1 = b.1.1) : a = b := by
    obtain ⟨⟨i, c, c'⟩, ha⟩ := a
    obtain ⟨⟨j, d, d'⟩, hb⟩ := b
    obtain rfl : i = j := hab
    obtain ⟨rfl, rfl⟩ := h.stay_unique ha hb
    rfl
  obtain ⟨routes, hr⟩ := VRP.exists_routes (E := E)
    (fun a b c h1 h2 => ext (Option.some.inj (h.depart_unique h1 h2).1))
    (fun a b c h1 h2 => ext (Option.some.inj (h.arrive_unique h1 h2).1))
    (fun a e => by
      have grow : ∀ {b}, TransGen E a b → u k a.1.1 < u k b.1.1 := fun e => by
        induction e with
        | single e => exact h.potential e
        | tail _ e ih => exact ih.trans (h.potential e)
      exact lt_irrefl _ (grow e))
  have cov (b : Visit) : b ∈ routes.flatten := (hr.mem_iff b).2 (Finset.mem_univ b)
  have foll (a b : Visit) : Follows routes a b ↔ E a b := by simpa using hr.follows_iff a b
  have head {b : Visit} {t : List Visit} (hb : b :: t ∈ routes) : ∃ c, z k none c (some b.1.1) b.1.2.1 = 1 := by
    obtain ⟨i, d, hi⟩ := h.exists_arrive b.2
    cases i with
    | none => exact ⟨d, hi⟩
    | some i =>
      obtain ⟨a, ha⟩ := h.exists_stay_of_depart hi
      exact absurd ⟨⟨(i, a, d), ha⟩, (foll _ _).2 hi⟩ ((start_iff hr.nodup (cov b)).1 ⟨t, hb⟩)
  have tail {b : Visit} {s : List Visit} (hb : s ++ [b] ∈ routes) : ∃ c, z k (some b.1.1) b.1.2.2 none c = 1 := by
    obtain ⟨j, d, hj⟩ := h.exists_depart b.2
    cases j with
    | none => exact ⟨d, hj⟩
    | some j =>
      obtain ⟨a, ha⟩ := h.exists_stay_of_arrive hj
      exact absurd ⟨⟨(j, d, a), ha⟩, (foll _ _).2 hj⟩ ((finish_iff hr.nodup (cov b)).1 ⟨s, hb⟩)
  have launch_unique {c d : C} {j j' : Option V} {c' d' : C} (h1 : z k none c j c' = 1) (h2 : z k none d j' d' = 1) :
      c = d ∧ j = j' ∧ c' = d' :=
    unique₃ (f := fun c j c' => z k none c j c') (fun _ _ _ => h.z_binary _ _ _ _ _) (h.launch k) h1 h2
  have back_unique {c d : C} {i i' : Option V} {c' d' : C} (h1 : z k i c none c' = 1) (h2 : z k i' d none d' = 1) :
      c' = d' ∧ i = i' ∧ c = d :=
    unique₃ (f := fun c' i c => z k i c none c') (fun _ _ _ => h.z_binary _ _ _ _ _)
      ((h.back k).trans_le (h.launch k)) h1 h2
  rcases routes with _ | ⟨r, rest⟩
  · have none_stays (j : V) (c c' : C) : w k j c c' ≠ 1 := fun e => by simpa using cov ⟨(j, c, c'), e⟩
    refine .inl ⟨fun i c j c' => (h.z_binary k i c j c').resolve_right fun e => ?_,
      fun j c c' => (h.w_binary k j c c').resolve_right (none_stays j c c')⟩
    cases j with
    | some j => exact (h.exists_stay_of_arrive e).elim fun b => none_stays _ _ _
    | none =>
      cases i with
      | some i => exact (h.exists_stay_of_depart e).elim fun a => none_stays _ _ _
      | none => simp [h.no_loop] at e
  · right
    obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil (hr.nonempty r (by simp))
    obtain ⟨c₀, h₀⟩ := head (b := b) (t := t) (by simp)
    obtain rfl : rest = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 fun r' hr' => ?_
      obtain ⟨b', t', rfl⟩ := List.exists_cons_of_ne_nil (hr.nonempty r' (by simp [hr']))
      obtain ⟨c, hc⟩ := head (b := b') (t := t') (by simp [hr'])
      obtain rfl : b = b' := ext (Option.some.inj (launch_unique h₀ hc).2.1)
      have hd : List.Disjoint (b :: t) (b :: t') := (List.pairwise_cons.1 (List.nodup_flatten.1 hr.nodup).2).1 _ hr'
      exact List.disjoint_left.1 hd (List.mem_cons_self (a := b)) List.mem_cons_self
    obtain ⟨s, l, hl⟩ : ∃ s l, b :: t = s ++ [l] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil b t)).symm⟩
    obtain ⟨c₁, h₁⟩ := tail (b := l) (s := s) (by simp [hl])
    have mem (a : Visit) : a ∈ b :: t := by simpa using cov a
    refine ⟨c₀, (b :: t).map Subtype.val, c₁, by simp, ?_, fun j c c' => ?_, fun i c j c' => ?_, fun c j c' => ?_,
      fun i c c' => ?_, h.no_loop k none⟩
    · rw [List.map_map]
      exact List.Nodup.map (fun _ _ => ext) (by simpa using hr.nodup)
    · refine ⟨fun e => List.mem_map.2 ⟨⟨_, e⟩, mem _, rfl⟩, fun e => ?_⟩
      obtain ⟨a, _, ha⟩ := List.mem_map.1 e
      simpa [ha] using a.2
    · constructor
      · intro e
        obtain ⟨a, ha⟩ := h.exists_stay_of_depart e
        obtain ⟨d, hd⟩ := h.exists_stay_of_arrive e
        obtain ⟨r, hr', hin⟩ := (foll ⟨(i, a, c), ha⟩ ⟨(j, c', d), hd⟩).2 e
        obtain rfl : r = b :: t := by simpa using hr'
        exact ⟨a, d, by simpa using hin.map Subtype.val⟩
      · rintro ⟨a, d, hin⟩
        obtain ⟨l', hl', e⟩ := List.infix_map_iff.1 hin
        obtain ⟨v, v', rfl⟩ : ∃ v v', l' = [v, v'] := List.length_eq_two.1 (by simpa using (congrArg List.length e).symm)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
        have := (foll v v').1 ⟨_, by simp, hl'⟩
        simpa [E, ← e.1, ← e.2] using this
    · constructor
      · intro e
        obtain ⟨rfl, hj, rfl⟩ := launch_unique e h₀
        obtain rfl := Option.some.inj hj
        exact ⟨rfl, b.1.2.2, t.map Subtype.val, by simp⟩
      · rintro ⟨rfl, d, t', e⟩
        simp only [List.map_cons, List.cons.injEq] at e
        simpa [e.1] using h₀
    · rw [hl]
      constructor
      · intro e
        obtain ⟨rfl, hi, rfl⟩ := back_unique e h₁
        obtain rfl := Option.some.inj hi
        exact ⟨rfl, s.map Subtype.val, l.1.2.1, by simp⟩
      · rintro ⟨rfl, s', a, e⟩
        rw [List.map_append, List.map_singleton] at e
        have := List.singleton_inj.1 (List.append_inj' e rfl).2
        simpa [this] using h₁

end VRP
