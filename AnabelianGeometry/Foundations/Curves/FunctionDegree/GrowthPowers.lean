import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem pow_inRiemannRoch_smul {f : F} {D : HDiv K F} (hf : InL D f) :
    ∀ i : ℕ, InL ((i : ℤ) • D) (f ^ i)
  | 0 => fun V t ht => by simp
  | i + 1 => by
    rw [pow_succ']
    refine inRiemannRoch_mono_divisor (fun V => le_of_eq ?_) (PadicSections.V.CPMove_mul_mem hf (pow_inRiemannRoch_smul hf i))
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

end UltralimitFunctionField
end G
end PadicSections
