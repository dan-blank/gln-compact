import GaussianModel.SteinbergForms.Leaf.Period.TwoPeriods

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped NNReal

section
variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} {r : ℝ≥0}
theorem nn_sub_le (h : ‖a‖₊ ≤ r) (k : ‖b‖₊ ≤ r) : ‖a - b‖₊ ≤ r := norm_sub_le' (r := r) h k
end

variable [SteinbergRankThree.Datum] {n : ℕ} {w : Valuation Curve ℝ≥0} {ρ ν : ℝ} {C D : ℝ≥0} {f g : Curve} {a b : Tilted} {x y : Roots ℂ_[ℓ]}

structure OnCircle (w : Valuation Curve ℝ≥0) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  teich (a : Tilted) : w (teich a) = ‖a‖₊
  le (f : Curve) : w f ≤ gauss ρ f
def Leads (w : Valuation Curve ℝ≥0) (ρ : ℝ) (C : ℝ≥0) (f : Curve) (a : Tilted) : Prop := ‖a‖₊ ≤ C ∧ w (f - teich a) ≤ pw ρ * C
theorem Leads.teich (h : ‖a‖₊ ≤ C) : Leads w ρ C (teich a) a := ⟨h, by simp⟩
namespace OnCircle
variable (o : OnCircle w ρ)
include o
theorem le_iff (h : Leads w ρ C f a) (l : pw ρ * C ≤ D) : w f ≤ D ↔ ‖a‖₊ ≤ D :=
  ⟨fun k => by simpa [o.teich] using w.map_sub_le k (h.2.trans l), fun k => by simpa using w.map_add_le (h.2.trans l) ((o.teich a).trans_le k)⟩
theorem sub (h : Leads w ρ C f a) (k : Leads w ρ C g b) : Leads w ρ C (f - g) (a - b) := ⟨nn_sub_le h.1 k.1, by
  convert w.map_add_le (w.map_sub_le h.2 k.2) ((o.le _).trans <| (teich_add o.pos (a - b) b).trans (mul_le_mul_right (max_le (nn_sub_le h.1 k.1) k.1) _)) using 2
  rw [sub_add_cancel]; ring⟩
theorem mul (h : Leads w ρ C f a) (k : Leads w ρ 1 g b) : Leads w ρ C (f * g) (a * b) := ⟨by simpa using mul_le_mul' h.1 k.1, by
  rw [show f * g - Leaf.teich (a * b) = f * (g - Leaf.teich b) + (f - Leaf.teich a) * Leaf.teich b by simp; ring]
  refine w.map_add_le ?_ ?_ <;> rw [map_mul]
  · grw [(o.le_iff h (mul_le_of_le_one_left' (negPower_le_one.2 o.pos.le))).2 h.1, k.2, mul_one, mul_comm]
  · grw [o.teich, k.1, h.2, mul_one]⟩
end OnCircle

namespace Roots
def root (x : Roots ℂ_[ℓ]) : Tilted := ((ℓ : ℚ_[ℓ])⁻¹ • x).coord
end Roots

end SteinbergForms.Leaf
