import VrpLean.Validity

/-!
# Finer cells never lower the optimum of the relaxation

When every cell of `N'` lies in a cell of `N`, dropped pairs stay dropped and prices do not fall, every solution of the
finer relaxation maps to one of the coarser relaxation that costs no more (`CellRelaxation.coarsen`). Any choice of
finer cells can be repaired to meet those conditions (`Cells.refine`).

This is about optimal values. A solver stopped early on the finer cells may still report a lower number.
-/

namespace VRP

variable {V C C' K R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section Push

variable [Fintype C] [Fintype C'] [DecidableEq C] (π : C' → C)

/-- The sum of `f` over the fine cells inside `c`. -/
def push (f : C' → R) (c : C) : R :=
  ∑ e, if π e = c then f e else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_push (f : C' → R) : ∑ c, push π f c = ∑ e, f e := by
  unfold push
  rw [Finset.sum_comm]
  simp

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype C] in
theorem push_sum {ι : Type*} [Fintype ι] (f : ι → C' → R) (c : C) :
    ∑ i, push π (f i) c = push π (fun e => ∑ i, f i e) c := by
  unfold push
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype C] in
theorem mul_push (g : C → R) (f : C' → R) (c : C) : g c * push π f c = push π (fun e => g (π e) * f e) c := by
  unfold push
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [← h]
  · simp

omit [Fintype C] in
theorem push_nonneg {f : C' → R} (hf : ∀ e, 0 ≤ f e) (c : C) : 0 ≤ push π f c :=
  Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hf]

omit [Fintype C] in
theorem push_le_sum {f : C' → R} (hf : ∀ e, 0 ≤ f e) (c : C) : push π f c ≤ ∑ e, f e :=
  Finset.sum_le_sum fun e _ => by split_ifs <;> simp [hf]

omit [Fintype C] in
theorem push₂_binary {f : C' → C' → R} (hf : ∀ a b, f a b = 0 ∨ f a b = 1) (h : ∑ a, ∑ b, f a b ≤ 1) (c c' : C) :
    push π (fun a => push π (f a) c') c = 0 ∨
      push π (fun a => push π (f a) c') c = 1 ∧ ∃ a b, π a = c ∧ π b = c' ∧ f a b = 1 := by
  have nonneg (a b : C') : 0 ≤ f a b := binary_nonneg (hf a b)
  by_cases hex : ∃ a b, π a = c ∧ π b = c' ∧ f a b = 1
  · obtain ⟨a, b, ha, hb, h1⟩ := hex
    refine .inr ⟨le_antisymm ?_ ?_, a, b, ha, hb, h1⟩
    · refine (push_le_sum π (fun a => push_nonneg π (nonneg a) c') c).trans (le_trans ?_ h)
      exact Finset.sum_le_sum fun a _ => push_le_sum π (nonneg a) c'
    · calc (1 : R) = if π b = c' then f a b else 0 := by simp [hb, h1]
        _ ≤ push π (f a) c' := Finset.single_le_sum (f := fun b => if π b = c' then f a b else 0)
          (fun b _ => by split_ifs <;> simp [nonneg]) (Finset.mem_univ b)
        _ = if π a = c then push π (f a) c' else 0 := by simp [ha]
        _ ≤ _ := Finset.single_le_sum (f := fun a => if π a = c then push π (f a) c' else 0)
          (fun a _ => by split_ifs <;> simp [push_nonneg π (nonneg a)]) (Finset.mem_univ a)
  · refine .inl (Finset.sum_eq_zero fun a _ => ?_)
    split_ifs with ha
    · refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hb
      · exact (hf a b).resolve_right fun h1 => hex ⟨a, b, ha, hb, h1⟩
      · rfl
    · rfl

end Push

/-- `N'` refines `N`: `parent` sends each fine cell to the coarse cell that contains it. -/
structure Refines {P : Mission V K R} (N' : Cells C' P) (N : Cells C P) (parent : C' → C) : Prop where
  lower_le : ∀ e, N.lower (parent e) ≤ N'.lower e
  le_upper : ∀ e, N'.upper e ≤ N.upper (parent e)
  /-- A child of a dropped pair is dropped. -/
  kept : ∀ i e j e', N'.kept i e j e' → N.kept i (parent e) j (parent e')
  /-- A child costs at least as much as its parent. -/
  price_le : ∀ i e j e', N'.kept i e j e' → N.price i (parent e) j (parent e') ≤ N'.price i e j e'

/-- A craft uses at most one pair between two given bodies. -/
theorem CellFlow.pair_le_one [Fintype V] [Fintype C] [Fintype K] {z : K → Option V → C → Option V → C → R}
    {w : K → V → C → C → R} {u : K → V → R} (h : CellFlow z w u) (k : K) (i j : Option V) :
    ∑ c, ∑ c', z k i c j c' ≤ 1 := by
  have nonneg (k i c j c') : 0 ≤ z k i c j c' := binary_nonneg (h.z_binary k i c j c')
  have le_body (k : K) : ∑ c, ∑ c', z k i c j c' ≤ ∑ c', ∑ i, ∑ c, z k i c j c' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun c' _ => Finset.single_le_sum (f := fun i => ∑ c, z k i c j c')
      (fun i _ => Finset.sum_nonneg fun c _ => nonneg k i c j c') (Finset.mem_univ i)
  refine (le_body k).trans ?_
  cases j with
  | none => exact (h.back k).trans_le (h.launch k)
  | some j =>
    rw [← h.visit j]
    exact Finset.single_le_sum (f := fun k => ∑ c', ∑ i, ∑ c, z k i c (some j) c')
      (fun k _ => Finset.sum_nonneg fun c' _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ =>
        nonneg k i c (some j) c') (Finset.mem_univ k)

/-- Every solution of the finer relaxation maps to one of the coarser relaxation that costs no more. -/
theorem CellRelaxation.coarsen [Fintype V] [Fintype C] [Fintype C'] [Fintype K] {P : Mission V K R}
    {N' : Cells C' P} {N : Cells C P} {π : C' → C} (hπ : Refines N' N π) {z : K → Option V → C' → Option V → C' → R}
    {w : K → V → C' → C' → R} {u : K → V → R} (h : CellRelaxation N' z w u) :
    ∃ z' w', CellRelaxation N z' w' u ∧ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z' k i c j c' ≤
      ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N'.price i c j c' * z k i c j c' := by
  classical
  have hz (k i c j c') := push₂_binary π (f := fun a b => z k i a j b) (fun _ _ => h.z_binary _ _ _ _ _)
    (h.toCellFlow.pair_le_one k i j) c c'
  have hw (k j c c') := push₂_binary π (f := w k j) (h.w_binary k j) (h.toCellFlow.stay_le_one k j) c c'
  have hcost (k : K) : ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * push π (fun a => push π (fun b => z k i a j b) c') c ≤
      ∑ i, ∑ c, ∑ j, ∑ c', N'.price i c j c' * z k i c j c' := by
    have (i : Option V) (j : Option V) (c c' : C) :
        N.price i c j c' * push π (fun a => push π (fun b => z k i a j b) c') c =
          push π (fun a => push π (fun b => N.price i (π a) j (π b) * z k i a j b) c') c := by
      rw [mul_push π (fun c => N.price i c j c')]
      refine congrArg (push π · c) (funext fun a => ?_)
      exact mul_push π (fun c' => N.price i (π a) j c') _ _
    simp only [this, push_sum, sum_push]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun b _ => ?_
    rcases h.z_binary k i a j b with h0 | h1
    · simp [h0]
    · simpa [h1] using hπ.price_le i a j b (h.kept k i a j b h1)
  refine ⟨fun k i c j c' => push π (fun a => push π (fun b => z k i a j b) c') c,
    fun k j c c' => push π (fun a => push π (fun b => w k j a b) c') c,
    ⟨⟨fun k i c j c' => (hz k i c j c').imp_right And.left, fun k j c c' => (hw k j c c').imp_right And.left,
      fun k i c c' => by simp [h.no_loop, push], fun j => ?_, fun k => ?_, fun k => ?_, fun k j c => ?_,
      fun k j c' => ?_, fun k i j hij => ?_⟩, fun k i c j c' e => ?_, fun k j c c' e => ?_, fun k => ?_, fun k => ?_,
      h.one_le, h.le_card⟩, Finset.sum_le_sum fun k _ => hcost k⟩
  · simpa only [push_sum, sum_push] using h.visit j
  · simpa only [push_sum, sum_push] using h.launch k
  · simpa only [push_sum, sum_push] using h.back k
  · simp only [push_sum, sum_push, h.arrive]
  · simp only [push_sum, sum_push, h.depart]
  · simpa only [push_sum, sum_push] using h.mtz k i j hij
  · rcases hz k i c j c' with h0 | ⟨_, a, b, rfl, rfl, h1⟩
    · simp [h0] at e
    · exact hπ.kept i a j b (h.kept k i a j b h1)
  · rcases hw k j c c' with h0 | ⟨_, a, b, rfl, rfl, h1⟩
    · simp [h0] at e
    · obtain ⟨θ, σ, h2, h3, h4, h5, h6⟩ := h.stay k j a b h1
      exact ⟨θ, σ, (hπ.lower_le a).trans h2, h3.trans (hπ.le_upper a), (hπ.lower_le b).trans h4,
        h5.trans (hπ.le_upper b), h6⟩
  · simpa only [push_sum, sum_push] using h.capacity k
  · exact (WithTop.coe_le_coe.2 (hcost k)).trans (h.budget k)

/-- A lower bound for the coarser relaxation is a lower bound for the finer one. -/
theorem Refines.bound_le [Fintype V] [Fintype C] [Fintype C'] [Fintype K] {P : Mission V K R}
    {N' : Cells C' P} {N : Cells C P} {π : C' → C} (hπ : Refines N' N π) {β : R}
    (hβ : ∀ z w u, CellRelaxation N z w u → β ≤ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N.price i c j c' * z k i c j c')
    {z : K → Option V → C' → Option V → C' → R} {w : K → V → C' → C' → R} {u : K → V → R}
    (h : CellRelaxation N' z w u) : β ≤ ∑ k, ∑ i, ∑ c, ∑ j, ∑ c', N'.price i c j c' * z k i c j c' := by
  obtain ⟨z', w', h', hle⟩ := h.coarsen hπ
  exact (hβ z' w' u h').trans hle

/-- If the coarser relaxation has no solution, neither has the finer one. -/
theorem Refines.infeasible [Fintype V] [Fintype C] [Fintype C'] [Fintype K] {P : Mission V K R}
    {N' : Cells C' P} {N : Cells C P} {π : C' → C} (hπ : Refines N' N π)
    (hN : ∀ z w u, ¬ CellRelaxation N z w u) : ∀ z w u, ¬ CellRelaxation N' z w u := fun _ _ u h => by
  obtain ⟨z, w, h', _⟩ := h.coarsen hπ
  exact hN z w u h'

/-- Finer cells repaired against `N`: children of dropped pairs are dropped and no child is cheaper than its parent.
The result is again a valid choice of cells: drops stay safe and prices stay below the costs. -/
def Cells.refine {P : Mission V K R} (N' : Cells C' P) (N : Cells C P) (π : C' → C)
    (lower_le : ∀ e, N.lower (π e) ≤ N'.lower e) (le_upper : ∀ e, N'.upper e ≤ N.upper (π e)) : Cells C' P where
  lower := N'.lower
  upper := N'.upper
  cover := N'.cover
  kept i e j e' := N'.kept i e j e' ∧ N.kept i (π e) j (π e')
  price i e j e' := max (N'.price i e j e') (N.price i (π e) j (π e'))
  safe_drop i e j e' t t' hij h1 h2 h3 h4 h :=
    ⟨N'.safe_drop i e j e' t t' hij h1 h2 h3 h4 h, N.safe_drop i _ j _ t t' hij ((lower_le e).trans h1)
      (h2.trans (le_upper e)) ((lower_le e').trans h3) (h4.trans (le_upper e')) h⟩
  price_le i e j e' t t' hk h1 h2 h3 h4 h :=
    max_le (N'.price_le i e j e' t t' hk.1 h1 h2 h3 h4 h) (N.price_le i _ j _ t t' hk.2 ((lower_le e).trans h1)
      (h2.trans (le_upper e)) ((lower_le e').trans h3) (h4.trans (le_upper e')) h)

omit [IsStrictOrderedRing R] in
theorem Cells.refines_refine {P : Mission V K R} (N' : Cells C' P) (N : Cells C P) (π : C' → C)
    (lower_le : ∀ e, N.lower (π e) ≤ N'.lower e) (le_upper : ∀ e, N'.upper e ≤ N.upper (π e)) :
    Refines (N'.refine N π lower_le le_upper) N π :=
  ⟨lower_le, le_upper, fun _ _ _ _ h => h.2, fun _ _ _ _ _ => le_max_right _ _⟩

end VRP
