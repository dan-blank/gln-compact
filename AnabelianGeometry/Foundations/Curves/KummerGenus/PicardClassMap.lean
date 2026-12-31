import Mathlib
import AnabelianGeometry.Foundations.Curves.KummerGenus.PicardDivisibleFunctions
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace PicTorsionClassMap

open B PicardDivisibleDivisorFunctions

variable {K F : Type} [Field K] [Field F] [Algebra K F] {l : ℕ}
  (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t) (hdp : ∀ D ∈ Prin K F, HDiv.deg D = 0) (hl : l ≠ 0)

include hU in
theorem picardTorsionClass_mul (a b : U (F := F) K l) : picardTorsionClass hdp hl (a * b) = picardTorsionClass hdp hl a + picardTorsionClass hdp hl b := by
  have hE : E (a * b) = E a + E b := E_eq hU hl (by
    rw [smul_add]; simpa using isDivOf_mul_add₇ (E_spec a) (E_spec b))
  apply Subtype.ext
  show (QuotientAddGroup.mk _ : PicardZero K F) = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
  rw [← QuotientAddGroup.mk_add]
  congr 1
  exact Subtype.ext hE

def rho : U (F := F) K l →* Multiplicative (Pic0Tors K F l) :=
  MonoidHom.mk' (fun h => Multiplicative.ofAdd (picardTorsionClass hdp hl h)) (fun a b => by
    rw [← ofAdd_add, picardTorsionClass_mul hU])

end PicTorsionClassMap
end G
end PadicSections
