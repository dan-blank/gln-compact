import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientNonzero
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.Lifts
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.Values
import AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GaloisActionOnPlaces₃

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem gp_gp_eq_gp_mul (hC : C.IsCurveModel) (σ τ : Ω ≃ₐ[K] Ω) (V : C.CurvePlace₂) : C.gp σ (C.gp τ V) = C.gp (σ * τ) V :=
  (GaloisActionLift.push_comp _ _ _ (GaloisActionLift.lift_mul C hC σ τ) V).symm

theorem galoisPlace_apply_inv (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (W : C.CurvePlace₂) : C.gp σ (C.gp σ⁻¹ W) = W := by
  rw [gp_gp_eq_gp_mul C hC, mul_inv_cancel, GaloisActionLift.galois_one_smul_place C hC]

theorem galoisPlace_injective₂ (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) : Function.Injective (C.gp σ) := by
  intro V V' h
  have := congrArg (C.gp σ⁻¹) h
  rwa [gp_gp_eq_gp_mul C hC, gp_gp_eq_gp_mul C hC, inv_mul_cancel, GaloisActionLift.galois_one_smul_place C hC, GaloisActionLift.galois_one_smul_place C hC] at this

theorem galoisDivisor_apply (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω) (D : C.Dv) (V : C.CurvePlace₂) : C.gs σ D (C.gp σ V) = D V := by
  unfold Cv.gs B.HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective (galoisPlace_injective₂ C hC σ) D V

end GaloisActionOnPlaces₃

end PadicSections.G.Mv
