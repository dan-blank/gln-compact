import ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.OneParameterSubgroup
import ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Statement
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs DworkFamily.St

theorem localComponent_mul_oneParameterSubgroup {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (w : RamanujanSelberg.Pl k) (b : LieAlgebraBasisIndex k r) (s : ℝ)
    (x : RamanujanSelberg.G k r) : cpt w (x * ec b s) = cpt w x := by
  rw [map_mul]
  suffices h : cpt w (ec b s) = 1 by rw [h, mul_one]
  ext i j
  simp [cpt, coe_ec_eq_one_add_map_exp_sub_one, Matrix.one_apply]
  rfl

end ArtinGaloisProofs.SliceDerivativeRegularity
