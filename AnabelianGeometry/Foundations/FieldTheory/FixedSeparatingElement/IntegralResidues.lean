import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section
namespace PadicSections
namespace G
namespace IntegralResidueLocalHom

open Polynomial

section Res

variable {K : Type} [Field K]

def rho (u : ValuationSubring (HE.Cl K)) : HE.below u →+* u :=
  ((algebraMap K (HE.Cl K)).comp (HE.below u).subtype).codRestrict u.toSubring (fun a => a.2)

instance rho_local (u : ValuationSubring (HE.Cl K)) : IsLocalHom (rho u) := by
  refine ⟨fun a ha => ?_⟩
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    apply not_isUnit_zero (M₀ := u)
    have : rho u a = 0 := Subtype.ext (by
      show algebraMap K (HE.Cl K) (a : K) = 0
      rw [h0, map_zero])
    rwa [this] at ha
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hinv : ((a : K))⁻¹ ∈ HE.below u := by
    show algebraMap K (HE.Cl K) (a : K)⁻¹ ∈ u
    have h2 : algebraMap K (HE.Cl K) (a : K) * (b : HE.Cl K) = 1 := congrArg Subtype.val hb
    rw [map_inv₀]
    have : (algebraMap K (HE.Cl K) (a : K))⁻¹ = (b : HE.Cl K) :=
      (eq_inv_of_mul_eq_one_right h2).symm
    rw [this]; exact b.2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

end Res

end IntegralResidueLocalHom
end G
end PadicSections
