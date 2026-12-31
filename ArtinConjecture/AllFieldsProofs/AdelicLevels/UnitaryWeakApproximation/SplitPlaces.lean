import ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs
import ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitarySplitting.Idempotent
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.UnitaryWeakApproximationAtP
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem adelicSplittingAtP_holds : AdelicSplittingAtP := fun k _ _ n p _ x => ThetaMeasures.UnitaryIdempotentSplitting.split_at k n p x

end ThetaMeasures.UnitaryWeakApproximationAtP
