import VrpLean.Model

/-!
# Time windows

`T i` is the moment service starts at customer `i`. A vehicle may wait for a window to open, never arrive after it
closes. A route can be served exactly when leaving as early as possible works (`exists_serves_iff`), and the big-M time
constraints say exactly that about every route (`exists_timeModel_iff`).
-/

namespace VRP

variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Travel and service times, the window `[ready i, due i]` for the start of service at each customer, and the
opening hours of the depot. `out j` and `back i` are the travel times from and to the depot. -/
structure Windows (V R : Type*) where
  travel : V → V → R
  out : V → R
  back : V → R
  service : V → R
  ready : V → R
  due : V → R
  opens : R
  closes : R

/-- The times `T` are a valid schedule for the route `r`. -/
structure Windows.Serves (W : Windows V R) (T : V → R) (r : List V) : Prop where
  window : ∀ i ∈ r, W.ready i ≤ T i ∧ T i ≤ W.due i
  first : ∀ j t, r = j :: t → W.opens + W.out j ≤ T j
  link : ∀ s i j t, r = s ++ i :: j :: t → T i + W.service i + W.travel i j ≤ T j
  last : ∀ s i, r = s ++ [i] → T i + W.service i + W.back i ≤ W.closes

/-- Service starts at `i` at time `τ`; from there, going on as early as possible, `r` is served on time. -/
def Windows.OnTimeFrom (W : Windows V R) (i : V) (τ : R) : List V → Prop
  | [] => τ + W.service i + W.back i ≤ W.closes
  | j :: r =>
    max (W.ready j) (τ + W.service i + W.travel i j) ≤ W.due j ∧
      W.OnTimeFrom j (max (W.ready j) (τ + W.service i + W.travel i j)) r

/-- Leaving the depot when it opens and never waiting longer than needed, the route is served on time. -/
def Windows.OnTime (W : Windows V R) : List V → Prop
  | [] => True
  | j :: r => max (W.ready j) (W.opens + W.out j) ≤ W.due j ∧ W.OnTimeFrom j (max (W.ready j) (W.opens + W.out j)) r

theorem Windows.Serves.onTimeFrom {W : Windows V R} {T : V → R} {l : List V} (h : W.Serves T l) (r : List V) :
    ∀ (s : List V) (i : V) (τ : R), l = s ++ i :: r → τ ≤ T i → W.OnTimeFrom i τ r := by
  induction r with
  | nil =>
    intro s i τ hl hτ
    have := h.last s i hl
    show τ + W.service i + W.back i ≤ W.closes
    linarith
  | cons j r ih =>
    intro s i τ hl hτ
    have hw := h.window j (by simp [hl])
    have hmax : max (W.ready j) (τ + W.service i + W.travel i j) ≤ T j :=
      max_le hw.1 (by linarith [h.link s i j r hl])
    exact ⟨hmax.trans hw.2, ih (s ++ [i]) j _ (by simp [hl]) hmax⟩

omit [IsStrictOrderedRing R] in
theorem Windows.OnTimeFrom.exists_times {W : Windows V R} (r : List V) :
    ∀ (i : V) (τ : R), (i :: r).Nodup → W.OnTimeFrom i τ r → ∃ T : V → R, T i = τ ∧
      (∀ a ∈ r, W.ready a ≤ T a ∧ T a ≤ W.due a) ∧
      (∀ s a b t, i :: r = s ++ a :: b :: t → T a + W.service a + W.travel a b ≤ T b) ∧
      (∀ s a, i :: r = s ++ [a] → T a + W.service a + W.back a ≤ W.closes) := by
  classical
  induction r with
  | nil =>
    intro i τ _ h
    refine ⟨fun _ => τ, rfl, by simp, fun s a b t hs => ?_, fun s a hs => ?_⟩
    · have := congrArg List.length hs
      simp at this
      omega
    · obtain rfl : i = a := by
        rcases s with _ | ⟨c, s⟩
        · simpa using hs
        · simp at hs
      exact h
  | cons j r ih =>
    intro i τ hn h
    obtain ⟨hi, hn'⟩ := List.nodup_cons.1 hn
    obtain ⟨T, hTj, hw, hl, hc⟩ := ih j _ hn' h.2
    have same {a : V} (ha : a ∈ j :: r) : Function.update T i τ a = T a :=
      Function.update_of_ne (fun e => hi (by rw [← e]; exact ha)) _ _
    refine ⟨Function.update T i τ, by simp, fun a ha => ?_, fun s a b t hs => ?_, fun s a hs => ?_⟩
    · rw [same ha]
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hTj]
        exact ⟨le_max_left _ _, h.1⟩
      · exact hw a ha
    · rcases s with _ | ⟨c, s⟩
      · simp only [List.nil_append, List.cons.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        rw [same (a := j) (by simp), hTj, Function.update_self]
        exact le_max_right _ _
      · simp only [List.cons_append, List.cons.injEq] at hs
        rw [same (by simp [hs.2]), same (by simp [hs.2])]
        exact hl s a b t hs.2
    · rcases s with _ | ⟨c, s⟩
      · simp at hs
      · simp only [List.cons_append, List.cons.injEq] at hs
        rw [same (by simp [hs.2])]
        exact hc s a hs.2

/-- A route has a valid schedule exactly when the earliest one is on time. -/
theorem exists_serves_iff {W : Windows V R} {r : List V} (hn : r.Nodup) : (∃ T, W.Serves T r) ↔ W.OnTime r := by
  cases r with
  | nil => exact ⟨fun _ => trivial, fun _ => ⟨0, by simp, by simp, by simp, by simp⟩⟩
  | cons j r =>
    constructor
    · rintro ⟨T, h⟩
      have hw := h.window j (by simp)
      have hmax := max_le hw.1 (h.first j r rfl)
      exact ⟨hmax.trans hw.2, h.onTimeFrom r [] j _ rfl hmax⟩
    · rintro ⟨hd, h⟩
      obtain ⟨T, hT, hw, hl, hc⟩ := Windows.OnTimeFrom.exists_times r j _ hn h
      refine ⟨T, fun i hi => ?_, fun i t hi => ?_, hl, hc⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        · rw [hT]
          exact ⟨le_max_left _ _, hd⟩
        · exact hw i hi
      · obtain ⟨rfl, _⟩ := List.cons.inj hi
        rw [hT]
        exact le_max_right _ _

/-- The big-M time constraints. -/
structure Windows.TimeModel (W : Windows V R) (M : R) (x : V → V → R) (start finish T : V → R) : Prop where
  window : ∀ i, W.ready i ≤ T i ∧ T i ≤ W.due i
  first : ∀ j, W.opens + W.out j - T j ≤ M * (1 - start j)
  link : ∀ i j, i ≠ j → T i + W.service i + W.travel i j - T j ≤ M * (1 - x i j)
  last : ∀ i, T i + W.service i + W.back i - W.closes ≤ M * (1 - finish i)

/-- `M` is large enough to switch off a constraint whose arc is not used. -/
structure Windows.LargeEnough (W : Windows V R) (M : R) : Prop where
  first : ∀ j, W.opens + W.out j - W.ready j ≤ M
  link : ∀ i j, i ≠ j → W.due i + W.service i + W.travel i j - W.ready j ≤ M
  last : ∀ i, W.due i + W.service i + W.back i - W.closes ≤ M

/-- On the arcs of a set of routes, the big-M constraints say that `T` is a valid schedule for every route. -/
theorem timeModel_iff {W : Windows V R} {M : R} (hM : W.LargeEnough M) {routes : List (List V)}
    (hn : routes.flatten.Nodup) (hc : ∀ i, i ∈ routes.flatten) {T : V → R} :
    W.TimeModel M (arcs routes) (starts routes) (finishes routes) T ↔ ∀ r ∈ routes, W.Serves T r := by
  constructor
  · intro h r hr
    refine ⟨fun i _ => h.window i, ?_, ?_, ?_⟩
    · rintro j t rfl
      have := h.first j
      rw [show starts (R := R) routes j = 1 from ite_eq_left ⟨t, hr⟩] at this
      linarith
    · rintro s i j t rfl
      have hf : Follows routes i j := follows_iff_split.2 ⟨s, t, hr⟩
      have hij : i ≠ j := by
        rintro rfl
        simpa using (split_unique hn (s := s) (s' := s ++ [i]) hr (by simpa using hr)).1
      have := h.link i j hij
      rw [arcs_eq_one.2 hf] at this
      linarith
    · rintro s i rfl
      have := h.last i
      rw [show finishes (R := R) routes i = 1 from ite_eq_left ⟨s, hr⟩] at this
      linarith
  · intro h
    have win (i : V) : W.ready i ≤ T i ∧ T i ≤ W.due i := by
      obtain ⟨r, hr, hi⟩ := List.mem_flatten.1 (hc i)
      exact (h r hr).window i hi
    refine ⟨win, fun j => ?_, fun i j hij => ?_, fun i => ?_⟩
    · unfold starts
      split_ifs with hs
      · obtain ⟨t, ht⟩ := hs
        linarith [(h _ ht).first j t rfl]
      · linarith [hM.first j, (win j).1]
    · unfold arcs
      split_ifs with hf
      · obtain ⟨s, t, ht⟩ := follows_iff_split.1 hf
        linarith [(h _ ht).link s i j t rfl]
      · linarith [hM.link i j hij, (win i).2, (win j).1]
    · unfold finishes
      split_ifs with hs
      · obtain ⟨s, ht⟩ := hs
        linarith [(h _ ht).last s i rfl]
      · linarith [hM.last i, (win i).2]

omit [IsStrictOrderedRing R] in
/-- Schedules of the separate routes fit together into one. -/
theorem exists_common_times {W : Windows V R} {routes : List (List V)} (hn : routes.flatten.Nodup)
    (h : ∀ r ∈ routes, ∃ T, W.Serves T r) : ∃ T, ∀ r ∈ routes, W.Serves T r := by
  classical
  choose! T hT using h
  let route (i : V) : List V := if hi : ∃ r ∈ routes, i ∈ r then hi.choose else []
  have hroute {r : List V} (hr : r ∈ routes) {i : V} (hi : i ∈ r) : route i = r := by
    have hex : ∃ r ∈ routes, i ∈ r := ⟨r, hr, hi⟩
    simp only [route, hex, ↓reduceDIte]
    by_contra hne
    exact ((List.nodup_flatten.1 hn).2.forall hex.choose_spec.1 hr hne) hex.choose_spec.2 hi
  refine ⟨fun i => T (route i) i, fun r hr => ⟨fun i hi => ?_, ?_, ?_, ?_⟩⟩
  · rw [hroute hr hi]
    exact (hT r hr).window i hi
  · intro j t e
    rw [hroute hr (by simp [e])]
    exact (hT r hr).first j t e
  · intro s i j t e
    rw [hroute hr (i := i) (by simp [e]), hroute hr (i := j) (by simp [e])]
    exact (hT r hr).link s i j t e
  · intro s i e
    rw [hroute hr (by simp [e])]
    exact (hT r hr).last s i e

/-- The time constraints can be met exactly when every route is on time leaving as early as possible. -/
theorem exists_timeModel_iff {W : Windows V R} {M : R} (hM : W.LargeEnough M) {routes : List (List V)}
    (hn : routes.flatten.Nodup) (hc : ∀ i, i ∈ routes.flatten) :
    (∃ T, W.TimeModel M (arcs routes) (starts routes) (finishes routes) T) ↔ ∀ r ∈ routes, W.OnTime r := by
  have nodup {r} (hr : r ∈ routes) : r.Nodup := (List.nodup_flatten.1 hn).1 r hr
  simp only [timeModel_iff hM hn hc]
  exact ⟨fun ⟨T, h⟩ r hr => (exists_serves_iff (nodup hr)).1 ⟨T, h r hr⟩,
    fun h => exists_common_times hn fun r hr => (exists_serves_iff (nodup hr)).2 (h r hr)⟩

/-- With positive demands, the arc variables that solve the model with time windows are exactly those of the
feasible sets of routes in which every route is on time. -/
theorem model_timeWindows_iff [Fintype V] {I : Instance V R} (hd : ∀ i, 0 < I.demand i) {W : Windows V R} {M : R}
    (hM : W.LargeEnough M) {x : V → V → R} {start finish : V → R} :
    (∃ u T, I.Model x start finish u ∧ W.TimeModel M x start finish T) ↔
      ∃ routes, I.Feasible routes ∧ (∀ r ∈ routes, W.OnTime r) ∧
        x = arcs routes ∧ start = starts routes ∧ finish = finishes routes := by
  constructor
  · rintro ⟨u, T, h, hT⟩
    obtain ⟨routes, hr, rfl, rfl, rfl⟩ := h.exists_routes hd
    exact ⟨routes, hr, (exists_timeModel_iff hM hr.nodup hr.covers).1 ⟨T, hT⟩, rfl, rfl, rfl⟩
  · rintro ⟨routes, hr, ht, rfl, rfl, rfl⟩
    obtain ⟨u, hu⟩ := hr.model fun i => (hd i).le
    obtain ⟨T, hT⟩ := (exists_timeModel_iff hM hr.nodup hr.covers).2 ht
    exact ⟨u, T, hu, hT⟩

end VRP
