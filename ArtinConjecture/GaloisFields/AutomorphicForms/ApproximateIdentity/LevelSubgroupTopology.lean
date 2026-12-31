import ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.LevelSubgroup
import ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicApproximationCoords
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

section arch
variable [IsTotallyComplex k]

def arch (A : InfinitePlace k → GL (Fin r) ℂ) : RamanujanSelberg.G k r :=
  ((Finset.univ : Finset (InfinitePlace k)).toList.map fun p => complexPlaceInclusion₂ p (A p)).prod

theorem component_complexEmbedding (v : RamanujanSelberg.Pl k) (p : InfinitePlace k) (A : GL (Fin r) ℂ) : cpt v (complexPlaceInclusion₂ p A) = 1 := by
  ext i j
  rw [cpt_val, jC_val_apply, ad_snd_add,
    show (ιp p (A.val i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j)).2 v = 0 from rfl, add_zero]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply, ad_snd_one]
  · simp [Matrix.one_apply, hij, ad_snd_zero]

end arch

end ArtinGaloisProofs.AdelicApproximationCoords
