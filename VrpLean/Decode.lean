import VrpLean.MTZ
import Mathlib.Data.Finset.Max

/-!
# From arcs back to routes

If every customer has at most one successor and at most one predecessor, and no chain of arcs closes a cycle,
the arcs are those of a set of routes (`exists_routes`). The routes are built by adding the customers in an order
in which each one comes after its predecessor.
-/

namespace VRP

open Relation

variable {V : Type*}

theorem follows_append_cons {A B : List (List V)} {r : List V} {i j : V} :
    Follows (A ++ r :: B) i j ↔ Follows (A ++ B) i j ∨ [i, j] <:+: r := by
  simp only [Follows, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨s, h | rfl | h, hs⟩
    · exact .inl ⟨s, .inl h, hs⟩
    · exact .inr hs
    · exact .inl ⟨s, .inr h, hs⟩
  · rintro (⟨s, h | h, hs⟩ | hs)
    · exact ⟨s, .inl h, hs⟩
    · exact ⟨s, .inr (.inr h), hs⟩
    · exact ⟨r, .inr (.inl rfl), hs⟩

/-- Adding `m` at the end of a route that ends in `p` adds the arc from `p` to `m` and no other. -/
theorem infix_concat_concat {l : List V} {p m i j : V} :
    [i, j] <:+: l ++ [p] ++ [m] ↔ [i, j] <:+: l ++ [p] ∨ i = p ∧ j = m := by
  have : [i, j] <:+ l ++ [p] ++ [m] ↔ i = p ∧ j = m := by
    constructor
    · rintro ⟨s, hs⟩
      have h : (s ++ [i]) ++ [j] = (l ++ [p]) ++ [m] := by simpa using hs
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      obtain ⟨_, h3⟩ := List.append_inj' h1 rfl
      simp_all
    · rintro ⟨rfl, rfl⟩
      exact ⟨l, by simp⟩
  rw [List.infix_concat_iff, this, or_comm]

/-- `routes` visits the customers of `S`, once each, and its arcs are those of `E` inside `S`. -/
structure Covers (E : V → V → Prop) (S : Finset V) (routes : List (List V)) : Prop where
  nonempty : ∀ r ∈ routes, r ≠ []
  nodup : routes.flatten.Nodup
  mem_iff : ∀ i, i ∈ routes.flatten ↔ i ∈ S
  follows_iff : ∀ i j, Follows routes i j ↔ i ∈ S ∧ j ∈ S ∧ E i j

/-- One more customer `m`, with no arc back into `S`, either extends the route of its predecessor or opens a new one. -/
theorem Covers.insert [DecidableEq V] {E : V → V → Prop} {S : Finset V} {routes : List (List V)}
    (h : Covers E S routes) (succ : ∀ a b c, E a b → E a c → b = c) (pred : ∀ a b c, E a c → E b c → a = b)
    {m : V} (hm : m ∉ S) (hmm : ¬ E m m) (out : ∀ i ∈ S, ¬ E m i) :
    ∃ routes', Covers E (insert m S) routes' := by
  have hmr : m ∉ routes.flatten := fun hx => hm ((h.mem_iff m).1 hx)
  by_cases hp : ∃ p ∈ S, E p m
  · obtain ⟨p, hpS, hpm⟩ := hp
    obtain ⟨r, hr, hpr⟩ := List.mem_flatten.1 ((h.mem_iff p).2 hpS)
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hpr
    obtain rfl : t = [] := by
      cases t with
      | nil => rfl
      | cons q t =>
        have hq := (h.follows_iff p q).1 ⟨_, hr, s, t, by simp⟩
        exact absurd (succ p q m hq.2.2 hpm ▸ hq.2.1) hm
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hr
    have perm : (A ++ (s ++ [p] ++ [m]) :: B).flatten.Perm (m :: (A ++ (s ++ [p]) :: B).flatten) := by
      simpa using (List.perm_middle (a := m) (l₁ := A.flatten ++ (s ++ [p])) (l₂ := B.flatten))
    refine ⟨A ++ (s ++ [p] ++ [m]) :: B, ⟨?_, ?_, fun i => ?_, fun i j => ?_⟩⟩
    · intro r hr
      rcases List.mem_append.1 hr with h1 | h1
      · exact h.nonempty r (by simp [h1])
      · rcases List.mem_cons.1 h1 with rfl | h1
        · simp
        · exact h.nonempty r (by simp [h1])
    · exact perm.nodup_iff.2 (List.nodup_cons.2 ⟨hmr, h.nodup⟩)
    · rw [perm.mem_iff, List.mem_cons, h.mem_iff, Finset.mem_insert]
    · rw [follows_append_cons, infix_concat_concat, ← or_assoc, ← follows_append_cons, h.follows_iff]
      simp only [Finset.mem_insert]
      constructor
      · rintro (⟨hi, hj, e⟩ | ⟨rfl, rfl⟩)
        · exact ⟨.inr hi, .inr hj, e⟩
        · exact ⟨.inr hpS, .inl rfl, hpm⟩
      · rintro ⟨rfl | hi, rfl | hj, e⟩
        · exact absurd e hmm
        · exact absurd e (out j hj)
        · exact .inr ⟨pred i p _ e hpm, rfl⟩
        · exact .inl ⟨hi, hj, e⟩
  · refine ⟨[m] :: routes, ⟨?_, ?_, fun i => ?_, fun i j => ?_⟩⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | h1
      · simp
      · exact h.nonempty r h1
    · simpa using ⟨by simpa using hmr, h.nodup⟩
    · rw [List.flatten_cons, List.singleton_append, List.mem_cons, h.mem_iff, Finset.mem_insert]
    · have single : ¬ [i, j] <:+: [m] := fun hx => by simpa using hx.length_le
      rw [show Follows ([m] :: routes) i j ↔ Follows routes i j by
        simpa [single] using follows_append_cons (A := []) (r := [m]) (B := routes) (i := i) (j := j), h.follows_iff]
      simp only [Finset.mem_insert]
      constructor
      · rintro ⟨hi, hj, e⟩
        exact ⟨.inr hi, .inr hj, e⟩
      · rintro ⟨rfl | hi, rfl | hj, e⟩
        · exact absurd e hmm
        · exact absurd e (out j hj)
        · exact absurd ⟨i, hi, e⟩ hp
        · exact ⟨hi, hj, e⟩

/-- Arcs with at most one successor and one predecessor per customer, and no cycle, are the arcs of a set of routes. -/
theorem exists_routes [Fintype V] {E : V → V → Prop} (succ : ∀ a b c, E a b → E a c → b = c)
    (pred : ∀ a b c, E a c → E b c → a = b) (acyclic : ∀ i, ¬ TransGen E i i) :
    ∃ routes, Covers E Finset.univ routes := by
  classical
  let before (i : V) : Finset V := {k | TransGen E k i}
  have lt {i j : V} (e : E i j) : (before i).card < (before j).card := by
    refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
    · simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.tail e
    · have : i ∈ before i := hsub (by simpa [before] using TransGen.single (r := E) e)
      exact acyclic i (by simpa [before] using this)
  refine Finset.induction_on_max_value (fun i => (before i).card) Finset.univ ?_ ?_
  · exact ⟨[], ⟨by simp, by simp, by simp, by simp [Follows]⟩⟩
  · rintro m S hm hmax ⟨routes, h⟩
    exact h.insert succ pred hm (fun e => acyclic m (.single e)) fun i hi e => absurd (lt e) (hmax i hi).not_gt

end VRP
