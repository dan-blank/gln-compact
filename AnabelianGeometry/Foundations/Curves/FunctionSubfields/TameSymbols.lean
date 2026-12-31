import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B V Classical

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem isDivOf_mul_add₁₂ {f g : L} {D E : HDiv k L} (hf : IsDivOf k L f D)
    (hg : IsDivOf k L g E) : IsDivOf k L (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv_neg₈ {f : L} {D : HDiv k L} (hf : IsDivOf k L f D) :
    IsDivOf k L f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_zpow_smul₂ {f : L} {D : HDiv k L} (hf : IsDivOf k L f D) (n : ℤ) :
    IsDivOf k L (f ^ n) (n • D) := fun V t ht => by
  rw [map_zpow₀, hf V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

end G
end PadicSections
