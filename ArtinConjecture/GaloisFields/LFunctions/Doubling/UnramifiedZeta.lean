import ArtinConjecture.GaloisFields.LFunctions.Doubling.UnramifiedTestFunction
import ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTwistZeta
open LocalCorrespondence ArtinGalois.AutZ
variable {x : LF}

theorem cont_unr (χ : x.Kˣ →* ℂˣ) (h : ∀ t : x.Kˣ, ‖(t : x.K)‖ = 1 → χ t = 1) : Continuous χ := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun t =>
    ⟨(fun s : x.Kˣ => (s : x.K)) ⁻¹' Metric.sphere 0 ‖(t : x.K)‖,
      (IsUltrametricDist.isOpen_sphere (0 : x.K) (norm_ne_zero_iff.2 t.ne_zero)).preimage Units.continuous_val,
      by simp, fun s hs => ?_⟩)
  have hs' : ‖(s : x.K)‖ = ‖(t : x.K)‖ := by simpa using hs
  have e : χ (s * t⁻¹) = 1 := h _ (by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hs', mul_inv_cancel₀ (norm_ne_zero_iff.2 t.ne_zero)])
  rwa [map_mul, map_inv, mul_inv_eq_one] at e

end ArtinGaloisProofs.UnramifiedTwistZeta
