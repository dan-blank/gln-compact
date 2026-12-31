import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.BialternantJacobiTrudi
import ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.WhittakerFunctional
import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.ShintaniCauchy
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.ShintaniFormula

variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem rho_deg0 {r : LocalCorrespondence.WD x N} (hU : r.Unr) (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) : r.ρ w = 1 := by
  have h : ∀ a : Fin N → ℂ, r.ρ w *ᵥ a = a := by
    intro a
    have ha : a ∈ r.inv := by rw [hU.2]; trivial
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at ha
    have := ha w hw
    simpa [sub_eq_zero] using this
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem deg_mul (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

theorem rho_pow {r : LocalCorrespondence.WD x N} (hU : r.Unr) (Φ w : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (m : ℕ)
    (hw : LocalCorrespondence.LF.deg w = -(m : ℤ)) : r.ρ w = r.ρ Φ ^ m := by
  have e : w = Φ ^ m * ((Φ ^ m)⁻¹ * w) := by group
  have h0 : LocalCorrespondence.LF.deg ((Φ ^ m)⁻¹ * w) = 0 := by
    rw [deg_mul, show (Φ ^ m)⁻¹ = Φ ^ (-(m : ℤ)) by simp, deg_zpow, hΦ, hw]; ring
  rw [e, map_mul, rho_deg0 hU _ h0, mul_one, map_pow]

end ArtinGaloisProofs.ShintaniFormula
