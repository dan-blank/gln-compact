import ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.UnipotentProduct
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction

variable {x : LocalCorrespondence.LF} {r : ℕ}

abbrev muP (D : LocalCorrespondence.Ms x) (r : ℕ) : Measure ((Fin r → x.K) × (Fin r → x.K)) :=
  (Measure.pi fun _ : Fin r => D.dx).prod (Measure.pi fun _ : Fin r => D.dx)

end ArtinGaloisProofs.StepLeftSideReduction
