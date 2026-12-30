import VrpLean.Validity
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hohmann floor

Bodies move on circular orbits around a center with gravitational parameter 1, so a body at radius `r` has speed `s`
with `s ^ 2 * r = 1`. A coasting craft keeps its energy `E` and the size `h` of its angular momentum. That alone bounds
from below the burn at each end of any arc between two orbits, whatever its plane, shape and duration, by the
corresponding burn of the Hohmann transfer (`State.floor_inner`, `State.floor_outer`).

That the energy and the angular momentum are conserved is taken as the description of an arc, not derived from the
equation of motion.
-/

namespace VRP

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The velocity of a craft at one end of an arc: away from the center, along the motion of the body, and out of the
plane of its orbit. -/
structure State (R : Type*) where
  radial : R
  along : R
  normal : R

namespace State

/-- At radius `r`, the craft is on an arc of energy `E` and angular momentum of size `h`. -/
structure OnArc (v : State R) (E h r : R) : Prop where
  energy : (v.radial ^ 2 + v.along ^ 2 + v.normal ^ 2) / 2 - 1 / r = E
  momentum : r ^ 2 * (v.along ^ 2 + v.normal ^ 2) = h ^ 2

/-- The square of the velocity change to or from a body of speed `s`. -/
def burnSq (v : State R) (s : R) : R :=
  v.radial ^ 2 + (v.along - s) ^ 2 + v.normal ^ 2

theorem OnArc.reach {v : State R} {E h r : R} (hv : v.OnArc E h r) (hr : 0 < r) : h ^ 2 / r ^ 2 - 2 / r ≤ 2 * E := by
  have h1 : h ^ 2 / r ^ 2 = v.along ^ 2 + v.normal ^ 2 := by
    rw [← hv.momentum]
    field_simp
  have h2 := hv.energy
  have h3 : 2 / r = 2 * (1 / r) := by ring
  rw [h1, h3]
  linarith [sq_nonneg v.radial]

/-- Tilted and retrograde arcs burn at least as much as a planar prograde one. -/
theorem OnArc.le_burnSq {v : State R} {E h r s : R} (hv : v.OnArc E h r) (hr : 0 < r) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hsr : s ^ 2 = 1 / r) : 2 * E + 3 / r - 2 * s * (h / r) ≤ v.burnSq s := by
  have h1 : v.along ≤ h / r := by
    rw [le_div_iff₀ hr]
    refine le_of_sq_le_sq ?_ hh
    nlinarith [hv.momentum, mul_nonneg (sq_nonneg r) (sq_nonneg v.normal)]
  have h2 := hv.energy
  have h3 : 3 / r = 3 * (1 / r) := by ring
  have h4 : v.burnSq s = 2 * E + 3 * (1 / r) - 2 * s * v.along := by
    unfold burnSq
    rw [← h2, show (v.along - s) ^ 2 = v.along ^ 2 - 2 * s * v.along + s ^ 2 by ring, hsr]
    ring
  rw [h3, h4]
  linarith [mul_le_mul_of_nonneg_left h1 hs]

end State

/-- The data of a transfer between circular orbits of radii `a ≤ b`: the speeds of the two bodies and the angular
momentum `g` of the Hohmann ellipse. -/
structure Orbits (a b sa sb g : R) : Prop where
  pos : 0 < a
  le : a ≤ b
  inner_nonneg : 0 ≤ sa
  outer_nonneg : 0 ≤ sb
  inner : sa ^ 2 = 1 / a
  outer : sb ^ 2 = 1 / b
  hohmann_nonneg : 0 ≤ g
  hohmann : g ^ 2 = 2 * a * b / (a + b)

namespace Orbits

variable {a b sa sb g : R}

omit [IsStrictOrderedRing R] in
theorem outer_pos (o : Orbits a b sa sb g) : 0 < b := o.pos.trans_le o.le

theorem le_hohmann (o : Orbits a b sa sb g) : a ≤ g ^ 2 := by
  have := o.pos
  have := o.outer_pos
  rw [o.hohmann, le_div_iff₀ (by positivity)]
  nlinarith [o.le]

theorem hohmann_le (o : Orbits a b sa sb g) : g ^ 2 ≤ b := by
  have := o.pos
  have := o.outer_pos
  rw [o.hohmann, div_le_iff₀ (by positivity)]
  nlinarith [o.le]

/-- On the Hohmann ellipse both ends are apsides, with the same energy. -/
theorem balance (o : Orbits a b sa sb g) : g ^ 2 / a ^ 2 - 2 / a = g ^ 2 / b ^ 2 - 2 / b := by
  have := o.pos
  have := o.outer_pos
  rw [o.hohmann]
  field_simp
  ring

theorem inner_le (o : Orbits a b sa sb g) : sa ≤ g / a := by
  have := o.pos
  refine le_of_sq_le_sq ?_ (div_nonneg o.hohmann_nonneg this.le)
  rw [o.inner, div_pow, div_le_div_iff₀ this (by positivity)]
  nlinarith [o.le_hohmann]

theorem le_outer (o : Orbits a b sa sb g) : g / b ≤ sb := by
  have := o.outer_pos
  refine le_of_sq_le_sq ?_ o.outer_nonneg
  rw [o.outer, div_pow, div_le_div_iff₀ (by positivity) this]
  nlinarith [o.hohmann_le]

theorem hohmann_div_le (o : Orbits a b sa sb g) : g / b ^ 2 ≤ sa / a := by
  have ha := o.pos
  have hb := o.outer_pos
  refine le_of_sq_le_sq ?_ (div_nonneg o.inner_nonneg ha.le)
  have h1 : (sa / a) ^ 2 = 1 / a ^ 3 := by rw [div_pow, o.inner]; field_simp
  have h2 : (g / b ^ 2) ^ 2 ≤ 1 / b ^ 3 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right o.hohmann_le (by positivity : 0 ≤ b ^ 3)]
  rw [h1]
  exact h2.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le o.le 3))

theorem outer_div_le (o : Orbits a b sa sb g) : sb / b ≤ g / a ^ 2 := by
  have ha := o.pos
  have hb := o.outer_pos
  refine le_of_sq_le_sq ?_ (div_nonneg o.hohmann_nonneg (by positivity))
  have h1 : (sb / b) ^ 2 = 1 / b ^ 3 := by rw [div_pow, o.outer]; field_simp
  have h2 : 1 / a ^ 3 ≤ (g / a ^ 2) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right o.le_hohmann (by positivity : 0 ≤ a ^ 3)]
  rw [h1]
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le o.le 3)).trans h2

end Orbits

variable {a b sa sb g E h : R} {v w : State R}

/-- The burn at the inner orbit is at least that of the Hohmann transfer. -/
theorem State.floor_inner (o : Orbits a b sa sb g) (hh : 0 ≤ h) (hv : v.OnArc E h a) (hw : w.OnArc E h b) :
    (g / a - sa) ^ 2 ≤ v.burnSq sa := by
  refine le_trans ?_ (hv.le_burnSq o.pos hh o.inner_nonneg o.inner)
  have expand (x : R) : (x / a - sa) ^ 2 = x ^ 2 / a ^ 2 - 2 / a + 3 / a - 2 * sa * (x / a) := by
    have : (x / a - sa) ^ 2 = x ^ 2 / a ^ 2 - 2 * sa * (x / a) + sa ^ 2 := by ring
    rw [this, o.inner]
    ring
  rcases le_total g h with hg | hg
  · have h1 := div_le_div_of_nonneg_right hg o.pos.le
    have h2 : (g / a - sa) ^ 2 ≤ (h / a - sa) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 o.inner_le) (by linarith) 2
    rw [expand h] at h2
    linarith [hv.reach o.pos]
  · have h1 : (h ^ 2 - g ^ 2) / b ^ 2 + 2 * (sa / a) * (g - h) =
        (g - h) * (2 * (sa / a) - (g + h) / b ^ 2) := by ring
    have h2 : (g + h) / b ^ 2 ≤ 2 * (g / b ^ 2) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg b)
    have h3 := mul_nonneg (sub_nonneg.2 hg) (by linarith [o.hohmann_div_le] : 0 ≤ 2 * (sa / a) - (g + h) / b ^ 2)
    rw [← h1] at h3
    rw [expand g, o.balance]
    have h4 : (h ^ 2 - g ^ 2) / b ^ 2 = h ^ 2 / b ^ 2 - g ^ 2 / b ^ 2 := by ring
    have h5 : 2 * (sa / a) * (g - h) = 2 * sa * (g / a) - 2 * sa * (h / a) := by ring
    linarith [hw.reach o.outer_pos]

/-- The burn at the outer orbit is at least that of the Hohmann transfer. -/
theorem State.floor_outer (o : Orbits a b sa sb g) (hh : 0 ≤ h) (hv : v.OnArc E h a) (hw : w.OnArc E h b) :
    (sb - g / b) ^ 2 ≤ w.burnSq sb := by
  refine le_trans ?_ (hw.le_burnSq o.outer_pos hh o.outer_nonneg o.outer)
  have expand (x : R) : (sb - x / b) ^ 2 = x ^ 2 / b ^ 2 - 2 / b + 3 / b - 2 * sb * (x / b) := by
    have : (sb - x / b) ^ 2 = x ^ 2 / b ^ 2 - 2 * sb * (x / b) + sb ^ 2 := by ring
    rw [this, o.outer]
    ring
  rcases le_total h g with hg | hg
  · have h1 := div_le_div_of_nonneg_right hg o.outer_pos.le
    have h2 : (sb - g / b) ^ 2 ≤ (sb - h / b) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 o.le_outer) (by linarith) 2
    rw [expand h] at h2
    linarith [hw.reach o.outer_pos]
  · have h1 : (h ^ 2 - g ^ 2) / a ^ 2 - 2 * (sb / b) * (h - g) =
        (h - g) * ((g + h) / a ^ 2 - 2 * (sb / b)) := by ring
    have h2 : 2 * (g / a ^ 2) ≤ (g + h) / a ^ 2 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)
    have h3 := mul_nonneg (sub_nonneg.2 hg) (by linarith [o.outer_div_le] : 0 ≤ (g + h) / a ^ 2 - 2 * (sb / b))
    rw [← h1] at h3
    rw [expand g, ← o.balance]
    have h4 : (h ^ 2 - g ^ 2) / a ^ 2 = h ^ 2 / a ^ 2 - g ^ 2 / a ^ 2 := by ring
    have h5 : 2 * (sb / b) * (h - g) = 2 * sb * (h / b) - 2 * sb * (g / b) := by ring
    linarith [hv.reach o.pos]

/-- The two burns together cost at least those of the Hohmann transfer. -/
theorem State.floor_total (o : Orbits a b sa sb g) (hh : 0 ≤ h) (hv : v.OnArc E h a) (hw : w.OnArc E h b) {p q : R}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpv : p ^ 2 = v.burnSq sa) (hqw : q ^ 2 = w.burnSq sb) :
    |g / a - sa| + |g / b - sb| ≤ p + q := by
  refine add_le_add (abs_le_of_sq_le_sq ?_ hp) (abs_le_of_sq_le_sq ?_ hq)
  · rw [hpv]
    exact State.floor_inner o hh hv hw
  · rw [hqw, show (g / b - sb) ^ 2 = (sb - g / b) ^ 2 by ring]
    exact State.floor_outer o hh hv hw

section Price

variable {V C K : Type*} {P : Mission V K R}

/-- Body `i` moves at radius `r i` with speed `s i`, and an allowed transfer costs at least the two burns of some arc
between its bodies. -/
def Mission.ArcCost (P : Mission V K R) (r s : Option V → R) : Prop :=
  ∀ i j t t', i ≠ j → P.Leg i j t t' → ∃ (E h p q : R) (v w : State R), 0 ≤ h ∧ v.OnArc E h (r i) ∧ w.OnArc E h (r j) ∧
    0 ≤ p ∧ 0 ≤ q ∧ p ^ 2 = v.burnSq (s i) ∧ q ^ 2 = w.burnSq (s j) ∧ p + q ≤ P.cost i j t (t' - t)

/-- Every allowed transfer costs at least the Hohmann transfer between its bodies. -/
theorem Mission.ArcCost.hohmann_le {r s : Option V → R} (hc : P.ArcCost r s) {g : Option V → Option V → R}
    (hg : ∀ i j, g i j = g j i) (ho : ∀ i j, i ≠ j → r i ≤ r j → Orbits (r i) (r j) (s i) (s j) (g i j))
    (i j : Option V) (t t' : R) (hij : i ≠ j) (hl : P.Leg i j t t') :
    |g i j / r i - s i| + |g i j / r j - s j| ≤ P.cost i j t (t' - t) := by
  obtain ⟨E, h, p, q, v, w, hh, hv, hw, hp, hq, h1, h2, h3⟩ := hc i j t t' hij hl
  refine le_trans ?_ h3
  rcases le_total (r i) (r j) with hr | hr
  · exact State.floor_total (ho i j hij hr) hh hv hw hp hq h1 h2
  · have := State.floor_total (ho j i hij.symm hr) hh hw hv hq hp h2 h1
    rw [hg i j]
    linarith

/-- Prices raised to a floor `f` that every allowed transfer respects. -/
def Cells.raise (N : Cells C P) (f : Option V → Option V → R)
    (hf : ∀ i j t t', i ≠ j → P.Leg i j t t' → f i j ≤ P.cost i j t (t' - t)) : Cells C P :=
  { N with
    kept := fun i c j c' => i ≠ j ∧ N.kept i c j c'
    price := fun i c j c' => max (N.price i c j c') (f i j)
    safe_drop := fun i c j c' t t' hij h1 h2 h3 h4 hl => ⟨hij, N.safe_drop i c j c' t t' hij h1 h2 h3 h4 hl⟩
    price_le := fun i c j c' t t' hk h1 h2 h3 h4 hl =>
      max_le (N.price_le i c j c' t t' hk.2 h1 h2 h3 h4 hl) (hf i j t t' hk.1 hl) }

end Price

end VRP
