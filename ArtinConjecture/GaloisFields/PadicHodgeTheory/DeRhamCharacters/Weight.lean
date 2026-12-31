import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamCharacters.PadicLogarithm
import ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArtinGaloisProofs.p82
noncomputable section
open Filter Topology PadicHodge
open ArtinSoluble.P (padicLogarithm)
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

theorem HasPadicLogarithm.map {K L : Type} [NormedField K] [NormedField L]
    (F : K →+* L) (hF : ∀ x, ‖F x‖ = ‖x‖) {x M : K} (h : HasPadicLogarithm x M) : HasPadicLogarithm (F x) (F M) := by
  obtain ⟨⟨N, hN⟩, t⟩ := h
  have c : Continuous F := (AddMonoidHomClass.isometry_of_norm F hF).continuous
  refine ⟨⟨N, by rw [← map_pow, ← map_one F, ← map_sub, hF]; exact hN⟩, ((c.tendsto M).comp t).congr fun n => ?_⟩
  simp [app, map_div₀]

theorem algebraMap_plog {x : ℚ_[p]} (hx : ‖x‖ = 1) : algebraMap ℚ_[p] (Qp p) (padicLogarithm x) = padicLogarithm (algebraMap ℚ_[p] (Qp p) x) := by
  have hxy : ‖algebraMap ℚ_[p] (Qp p) x‖ = 1 := by rw [norm_algebraMap', hx]
  obtain ⟨N, hN⟩ := unit_small hxy
  rw [← map_pow, ← map_one (algebraMap ℚ_[p] (Qp p)), ← map_sub, norm_algebraMap'] at hN
  obtain ⟨L, t⟩ := cauchySeq_tendsto_of_complete (cauchy p hN)
  have h : HasPadicLogarithm x L := ⟨⟨N, hN⟩, t⟩
  rw [h.eq p]
  exact ((HasPadicLogarithm.map (algebraMap ℚ_[p] (Qp p)) (fun y => norm_algebraMap' _ y) h).eq p).symm

theorem epsL_norm (g : Γ p) : ‖(epsL g : Qp p)‖ = 1 := by
  rw [cyclotomicCharacter_val_eq_algebraMap, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), norm_algebraMap']
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem logEps_eq (g : Γ p) : algebraMap ℚ_[p] (Qp p) (ArtinSoluble.P.logEps g) = padicLogarithm (epsL g : Qp p) :=
  algebraMap_plog (x := (((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))
    (PadicInt.isUnit_iff.1 (Units.isUnit _))

end
end ArtinGaloisProofs.p82
