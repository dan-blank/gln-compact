import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements
import AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_push_pow_add₂ (s : ConstantPreservingAut₃ k F) (a b : ℕ) (V : HPlace k F) :
    HPlace.push (ConstantPreservingAutPowers.pow s (a + b)) V = HPlace.push (ConstantPreservingAutPowers.pow s a) (HPlace.push (ConstantPreservingAutPowers.pow s b) V) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (ConstantPreservingAutPowers.push_one _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    change HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s (a + b))) V =
      HPlace.push (ConstantPreservingAutPowers.mul s (ConstantPreservingAutPowers.pow s a)) (HPlace.push (ConstantPreservingAutPowers.pow s b) V)
    rw [ConstantPreservingAutPowers.push_mul, ConstantPreservingAutPowers.push_mul, ih]

theorem place_push_pow_mul_eq_self (s : ConstantPreservingAut₃ k F) (a : ℕ) (V : HPlace k F)
    (h : HPlace.push (ConstantPreservingAutPowers.pow s a) V = V) (c : ℕ) :
    HPlace.push (ConstantPreservingAutPowers.pow s (a * c)) V = V := by
  induction c with
  | zero => rw [Nat.mul_zero]; exact ConstantPreservingAutPowers.push_one V
  | succ c ih => rw [Nat.mul_succ, place_push_pow_add₂, h, ih]

end

end O
end PadicSections
