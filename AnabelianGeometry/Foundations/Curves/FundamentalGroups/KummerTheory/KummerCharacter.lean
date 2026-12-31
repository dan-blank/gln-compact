import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.StabilizerFixesRoot
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.PlaceBelow

noncomputable section

namespace PadicSections
namespace K
namespace KummerCharacterOfRoot

open ConstantRootsOfUnity

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]

theorem quot_const [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E)
    (hw : w ^ n = algebraMap F E h) (τ σ : E ≃ₐ[F] E) : σ (τ w / w) = τ w / w := by
  by_cases hw0 : w = 0
  · simp [hw0]
  have hh : algebraMap F E h ≠ 0 := by rw [← hw]; exact pow_ne_zero _ hw0
  have h1 : (τ w / w) ^ n = 1 := by
    rw [div_pow, ← map_pow, hw, τ.commutes, div_self hh]
  obtain ⟨c, hc⟩ := rootConst ((algebraMap F E).comp (algebraMap Om F)) n hn _ h1
  rw [← hc]
  exact σ.commutes _

def chi [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E) (hw0 : w ≠ 0)
    (hw : w ^ n = algebraMap F E h) : (E ≃ₐ[F] E) →* Eˣ where
  toFun τ := Units.mk0 (τ w / w) (div_ne_zero ((map_ne_zero τ).2 hw0) hw0)
  map_one' := by ext; simp [hw0]
  map_mul' σ τ := by
    ext
    simp only [Units.val_mk0, Units.val_mul, AlgEquiv.mul_apply]
    have e : τ w = (τ w / w) * w := by field_simp
    conv_lhs => rw [e, map_mul, quot_const (Om := Om) n hn h w hw τ σ]
    ring

theorem mem_ker [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) (h : F) (w : E) (hw0 : w ≠ 0)
    (hw : w ^ n = algebraMap F E h) (τ : E ≃ₐ[F] E) :
    τ ∈ (chi (Om := Om) n hn h w hw0 hw).ker ↔ τ w = w := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change τ w / w = 1 ↔ _
  exact div_eq_one_iff_eq hw0

end KummerCharacterOfRoot
end K
end PadicSections

end
