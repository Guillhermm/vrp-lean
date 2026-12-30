import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Lower bounds of a cost over a box

A cost that varies slowly is bounded below on a whole box by its values at a few points (`sampled_bound`), and a box cut
into pieces inherits the smallest of the bounds of its pieces (`cover_bound`).
-/

namespace VRP

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `G` changes over `B` by at most `M₁` per unit of the first variable and `M₂` per unit of the second. -/
def SlowOn (B : Set (R × R)) (G : R × R → R) (M₁ M₂ : R) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, G a - G b ≤ M₁ * |a.1 - b.1| + M₂ * |a.2 - b.2|

/-- If every point of the box is within `h₁ / 2` and `h₂ / 2` of a sample, and the computed values `v` exceed the true
ones by at most `ε`, the smallest computed value minus the errors is a lower bound over the whole box. -/
theorem sampled_bound {B : Set (R × R)} {G v : R × R → R} {M₁ M₂ h₁ h₂ ε L : R} (hG : SlowOn B G M₁ M₂)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) {S : Finset (R × R)} (hS : ∀ a ∈ S, a ∈ B)
    (near : ∀ b ∈ B, ∃ a ∈ S, |a.1 - b.1| ≤ h₁ / 2 ∧ |a.2 - b.2| ≤ h₂ / 2) (hv : ∀ a ∈ S, v a - G a ≤ ε)
    (hL : ∀ a ∈ S, L ≤ v a - ε - (M₁ * h₁ + M₂ * h₂) / 2) : ∀ b ∈ B, L ≤ G b := by
  intro b hb
  obtain ⟨a, ha, h1, h2⟩ := near b hb
  linarith [hG a (hS a ha) b hb, hv a ha, hL a ha, mul_le_mul_of_nonneg_left h1 hM₁, mul_le_mul_of_nonneg_left h2 hM₂]

omit [Field R] [IsStrictOrderedRing R] in
/-- Bounds on the pieces of a box give a bound on the box, whatever the pieces and however each bound was found. -/
theorem cover_bound {α ι : Type*} {B : Set α} {G : α → R} {pieces : Finset ι} {piece : ι → Set α} {bound : ι → R}
    (cover : ∀ b ∈ B, ∃ i ∈ pieces, b ∈ piece i) (hb : ∀ i ∈ pieces, ∀ b ∈ B, b ∈ piece i → bound i ≤ G b) {L : R}
    (hL : ∀ i ∈ pieces, L ≤ bound i) : ∀ b ∈ B, L ≤ G b := by
  intro b h
  obtain ⟨i, hi, h'⟩ := cover b h
  exact (hL i hi).trans (hb i hi b h h')

end VRP
