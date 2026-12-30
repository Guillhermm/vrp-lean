import VrpLean.Decode
import Mathlib.Data.List.Nodup

/-!
# The two-index integer model with load variables

`x i j` says that a vehicle goes from customer `i` straight to customer `j`, `start j` that `j` is the first
customer of a route, `finish i` that `i` is the last one, and `u i` is at least the load collected up to and including `i`.
With positive demands, the values of `x`, `start` and `finish` that solve the model are exactly those of the feasible
sets of routes (`model_iff`). The number of vehicles is not limited.
-/

namespace VRP

open Relation

variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The constraints of the model. `start` and `finish` are the arcs that leave and enter the depot. -/
structure Instance.Model [Fintype V] (I : Instance V R) (x : V → V → R) (start finish u : V → R) : Prop where
  arc : IsArcVector x
  start_binary : ∀ j, start j = 0 ∨ start j = 1
  finish_binary : ∀ i, finish i = 0 ∨ finish i = 1
  enter : ∀ j, start j + ∑ i, x i j = 1
  leave : ∀ i, finish i + ∑ j, x i j = 1
  load : ∀ i j, i ≠ j → u i - u j + I.capacity * x i j ≤ I.capacity - I.demand j
  demand_le : ∀ i, I.demand i ≤ u i
  le_capacity : ∀ i, u i ≤ I.capacity

open Classical in
/-- `1` on the first customer of each route. -/
noncomputable def starts (routes : List (List V)) (j : V) : R :=
  if ∃ t, j :: t ∈ routes then 1 else 0

open Classical in
/-- `1` on the last customer of each route. -/
noncomputable def finishes (routes : List (List V)) (i : V) : R :=
  if ∃ s, s ++ [i] ∈ routes then 1 else 0

/-- A customer sits in one route only, at one position only. -/
theorem split_unique {routes : List (List V)} (h : routes.flatten.Nodup) {s t s' t' : List V} {i : V}
    (h1 : s ++ i :: t ∈ routes) (h2 : s' ++ i :: t' ∈ routes) : s = s' ∧ t = t' := by
  obtain ⟨hn, hd⟩ := List.nodup_flatten.1 h
  have heq : s ++ i :: t = s' ++ i :: t' := by
    by_contra hne
    exact (hd.forall h1 h2 hne) (a := i) (by simp) (by simp)
  have notin : ∀ {a b : List V}, a ++ i :: b ∈ routes → i ∉ a := fun hr ha => by
    have := hn _ hr
    rw [List.nodup_append] at this
    exact this.2.2 i ha i (by simp) rfl
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil => simpa using heq
    | cons b s' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (by simp [heq.1]) (notin h2)
  | cons a s _ =>
    have h3 := List.append_eq_append_iff.1 heq
    rcases h3 with ⟨c, hc, hd'⟩ | ⟨c, hc, hd'⟩
    · cases c with
      | nil => simp_all
      | cons b c =>
        simp only [List.cons_append, List.cons.injEq] at hd'
        exact absurd (by simp [hc, hd'.1]) (notin h2)
    · cases c with
      | nil => simp_all
      | cons b c =>
        simp only [List.cons_append, List.cons.injEq] at hd'
        exact absurd (by simp [hc, hd'.1]) (notin h1)

theorem follows_iff_split {routes : List (List V)} {i j : V} :
    Follows routes i j ↔ ∃ s t, s ++ i :: j :: t ∈ routes := by
  constructor
  · rintro ⟨r, hr, s, t, rfl⟩
    exact ⟨s, t, by simpa using hr⟩
  · rintro ⟨s, t, h⟩
    exact ⟨_, h, s, t, by simp⟩

theorem follows_succ {routes : List (List V)} (h : routes.flatten.Nodup) {i j k : V}
    (hj : Follows routes i j) (hk : Follows routes i k) : j = k := by
  obtain ⟨s, t, h1⟩ := follows_iff_split.1 hj
  obtain ⟨s', t', h2⟩ := follows_iff_split.1 hk
  simpa using congrArg List.head? (split_unique h h1 h2).2

theorem follows_pred {routes : List (List V)} (h : routes.flatten.Nodup) {i j k : V}
    (hi : Follows routes i k) (hj : Follows routes j k) : i = j := by
  obtain ⟨s, t, h1⟩ := follows_iff_split.1 hi
  obtain ⟨s', t', h2⟩ := follows_iff_split.1 hj
  have := (split_unique h (s := s ++ [i]) (s' := s' ++ [j]) (by simpa using h1) (by simpa using h2)).1
  exact (List.append_inj' this rfl).2 |> List.singleton_inj.1

theorem exists_split {routes : List (List V)} {i : V} (h : i ∈ routes.flatten) :
    ∃ s t, s ++ i :: t ∈ routes := by
  obtain ⟨r, hr, hi⟩ := List.mem_flatten.1 h
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hi
  exact ⟨s, t, hr⟩

/-- Either `j` opens a route or some customer comes right before it, and not both. -/
theorem start_iff {routes : List (List V)} (h : routes.flatten.Nodup) {j : V} (hj : j ∈ routes.flatten) :
    (∃ t, j :: t ∈ routes) ↔ ¬ ∃ i, Follows routes i j := by
  constructor
  · rintro ⟨t, h1⟩ ⟨i, hi⟩
    obtain ⟨s, t', h2⟩ := follows_iff_split.1 hi
    simpa using (split_unique h (s := []) (s' := s ++ [i]) h1 (by simpa using h2)).1
  · intro hn
    obtain ⟨s, t, h1⟩ := exists_split hj
    rcases List.eq_nil_or_concat s with rfl | ⟨s, i, rfl⟩
    · exact ⟨t, h1⟩
    · exact absurd ⟨i, follows_iff_split.2 ⟨s, t, by simpa using h1⟩⟩ hn

theorem finish_iff {routes : List (List V)} (h : routes.flatten.Nodup) {i : V} (hi : i ∈ routes.flatten) :
    (∃ s, s ++ [i] ∈ routes) ↔ ¬ ∃ j, Follows routes i j := by
  constructor
  · rintro ⟨s, h1⟩ ⟨j, hj⟩
    obtain ⟨s', t, h2⟩ := follows_iff_split.1 hj
    simpa using (split_unique h h1 h2).2
  · intro hn
    obtain ⟨s, t, h1⟩ := exists_split hi
    cases t with
    | nil => exact ⟨s, h1⟩
    | cons j t => exact absurd ⟨j, follows_iff_split.2 ⟨s, t, h1⟩⟩ hn

omit [LinearOrder R] [IsStrictOrderedRing R] in
open Classical in
/-- A sum of zeros and at most one `1`. -/
theorem sum_indicator [Fintype V] {P : V → Prop} (h : ∀ a b, P a → P b → a = b) :
    ∑ i, (if P i then (1 : R) else 0) = if ∃ i, P i then 1 else 0 := by
  by_cases he : ∃ i, P i
  · obtain ⟨a, ha⟩ := he
    rw [ite_eq_left ⟨a, ha⟩, Finset.sum_eq_single a (fun b _ hb => ite_eq_right fun hP => hb (h b a hP ha)) (by simp),
      ite_eq_left ha]
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hP => he ⟨i, hP⟩

/-- A feasible set of routes solves the model. -/
theorem Instance.Feasible.model [Fintype V] {I : Instance V R} (hd : ∀ i, 0 ≤ I.demand i)
    {routes : List (List V)} (h : I.Feasible routes) :
    ∃ u, I.Model (VRP.arcs routes) (starts routes) (finishes routes) u := by
  classical
  choose s t hst using fun i => exists_split (h.covers i)
  have nonneg (l : List V) : 0 ≤ (l.map I.demand).sum :=
    List.sum_nonneg fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha; exact hd i
  have lower (i : V) : I.demand i ≤ ((s i).map I.demand).sum + I.demand i := by linarith [nonneg (s i)]
  have upper (i : V) : ((s i).map I.demand).sum + I.demand i ≤ I.capacity := by
    have := h.capacity _ (hst i)
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this
    linarith [nonneg (t i)]
  refine ⟨fun i => ((s i).map I.demand).sum + I.demand i, h.arcs.1, fun j => ?_, fun i => ?_, fun j => ?_,
    fun i => ?_, fun i j _ => ?_, lower, upper⟩
  · unfold starts; split_ifs <;> simp
  · unfold finishes; split_ifs <;> simp
  · unfold starts VRP.arcs
    rw [sum_indicator fun a b => follows_pred h.nodup]
    simp only [start_iff h.nodup (h.covers j)]
    split_ifs <;> simp
  · unfold finishes VRP.arcs
    rw [sum_indicator fun a b => follows_succ h.nodup]
    simp only [finish_iff h.nodup (h.covers i)]
    split_ifs <;> simp
  · by_cases hij : Follows routes i j
    · obtain ⟨s', t', h1⟩ := follows_iff_split.1 hij
      have hi := (split_unique h.nodup (hst i) h1).1
      have hj := (split_unique h.nodup (hst j) (s' := s' ++ [i]) (t' := t') (by simpa using h1)).1
      rw [arcs_eq_one.2 hij]
      simp [hi, hj]
    · rw [show VRP.arcs (R := R) routes i j = 0 by simp [VRP.arcs, hij]]
      linarith [upper i, lower j]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem eq_ite_of_binary {a : R} {P : Prop} [Decidable P] (h : a = 0 ∨ a = 1) (hP : a = 1 ↔ P) :
    a = if P then 1 else 0 := by
  split_ifs with hp
  · exact hP.2 hp
  · exact h.resolve_right fun h1 => hp (hP.1 h1)

/-- A binary family whose sum is at most `1` has at most one `1`. -/
theorem eq_of_sum_le_one [Fintype V] {f : V → R} (hf : ∀ i, f i = 0 ∨ f i = 1) (h : ∑ i, f i ≤ 1) {a b : V}
    (ha : f a = 1) (hb : f b = 1) : a = b := by
  classical
  by_contra hne
  have : ∑ i ∈ {a, b}, f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by rcases hf i with h | h <;> simp [h]
  rw [Finset.sum_pair hne, ha, hb] at this
  linarith

/-- Every solution of the model comes from a feasible set of routes. -/
theorem Instance.Model.exists_routes [Fintype V] {I : Instance V R} (hd : ∀ i, 0 < I.demand i) {x : V → V → R}
    {start finish u : V → R} (h : I.Model x start finish u) :
    ∃ routes, I.Feasible routes ∧ x = VRP.arcs routes ∧ start = starts routes ∧ finish = finishes routes := by
  classical
  have step {i j : V} (e : Chosen x i j) : u i + I.demand j ≤ u j := by
    have := h.load i j (h.arc.ne e)
    rw [show x i j = 1 from e] at this
    linarith
  have grow {i j : V} (e : TransGen (Chosen x) i j) : u i < u j := by
    induction e with
    | @single j e => linarith [step e, hd j]
    | @tail b c _ e ih => linarith [step e, hd c]
  have start_nonneg (j : V) : 0 ≤ start j := by rcases h.start_binary j with h | h <;> simp [h]
  have finish_nonneg (j : V) : 0 ≤ finish j := by rcases h.finish_binary j with h | h <;> simp [h]
  obtain ⟨routes, hr⟩ := VRP.exists_routes (E := Chosen x)
    (fun a _ _ => eq_of_sum_le_one (h.arc.zero_or_one a) (by linarith [h.leave a, finish_nonneg a]))
    (fun _ _ c => eq_of_sum_le_one (h.arc.zero_or_one · c) (by linarith [h.enter c, start_nonneg c]))
    (fun i e => lt_irrefl _ (grow e))
  have cov (i : V) : i ∈ routes.flatten := (hr.mem_iff i).2 (Finset.mem_univ i)
  have foll (i j : V) : x i j = 1 ↔ Follows routes i j := by simpa [Chosen] using (hr.follows_iff i j).symm
  have hx : x = VRP.arcs routes := by
    funext i j
    exact eq_ite_of_binary (h.arc.zero_or_one i j) (foll i j)
  have sum_le (s : List V) (i : V) (t : List V) (hm : s ++ i :: t ∈ routes) :
      ((s ++ [i]).map I.demand).sum ≤ u i := by
    induction s using List.reverseRecOn generalizing i t with
    | nil => simpa using h.demand_le i
    | append_singleton s p ih =>
      have h1 := ih p (i :: t) (by simpa using hm)
      have h2 := step ((foll p i).2 (follows_iff_split.2 ⟨s, t, by simpa using hm⟩))
      rw [List.map_append, List.sum_append]
      simpa using (add_le_add_left h1 (I.demand i)).trans h2
  refine ⟨routes, ⟨hr.nonempty, hr.nodup, cov, fun r hm => ?_⟩, hx, ?_, ?_⟩
  · rcases List.eq_nil_or_concat r with rfl | ⟨s, i, rfl⟩
    · exact absurd rfl (hr.nonempty _ hm)
    · rw [List.concat_eq_append] at hm ⊢
      exact (sum_le s i [] hm).trans (h.le_capacity i)
  · funext j
    have := h.enter j
    rw [hx] at this
    unfold VRP.arcs at this
    rw [sum_indicator fun a b => follows_pred hr.nodup] at this
    unfold starts
    simp only [start_iff hr.nodup (cov j)]
    split_ifs at this ⊢ <;> simp_all
  · funext i
    have := h.leave i
    rw [hx] at this
    unfold VRP.arcs at this
    rw [sum_indicator fun a b => follows_succ hr.nodup] at this
    unfold finishes
    simp only [finish_iff hr.nodup (cov i)]
    split_ifs at this ⊢ <;> simp_all

/-- With positive demands, the arc variables that solve the model are exactly those of the feasible sets of routes. -/
theorem model_iff [Fintype V] {I : Instance V R} (hd : ∀ i, 0 < I.demand i) {x : V → V → R} {start finish : V → R} :
    (∃ u, I.Model x start finish u) ↔
      ∃ routes, I.Feasible routes ∧ x = arcs routes ∧ start = starts routes ∧ finish = finishes routes := by
  constructor
  · rintro ⟨_, h⟩
    exact h.exists_routes hd
  · rintro ⟨_, h, rfl, rfl, rfl⟩
    exact h.model fun i => (hd i).le

end VRP
