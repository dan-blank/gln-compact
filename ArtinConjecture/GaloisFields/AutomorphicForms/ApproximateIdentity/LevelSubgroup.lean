import ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.AdelicCoordinates
import ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicApproximationCoords
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem ad_snd_add (a b : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (a + b).2 w = a.2 w + b.2 w := rfl
theorem ad_snd_one (w : RamanujanSelberg.Pl k) : (1 : RamanujanSelberg.Ad k).2 w = 1 := rfl
theorem ad_snd_zero (w : RamanujanSelberg.Pl k) : (0 : RamanujanSelberg.Ad k).2 w = 0 := rfl

theorem cpt_val (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k r) (i j : Fin r) : (cpt w y).val i j = (y.val i j).2 w := rfl

end ArtinGaloisProofs.AdelicApproximationCoords
