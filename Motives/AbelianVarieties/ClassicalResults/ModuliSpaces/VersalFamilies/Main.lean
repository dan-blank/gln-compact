import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PuncturedCone
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ProjectiveOpenSets
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.JouanolouCover
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.KernelCardinality
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PolarisationKernel
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocusOpen
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocusInvariant
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocus
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.UniversalFamily
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Versality
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.BasePoints
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.Existence
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.BaseChange
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ValueAtPoints
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TateModuleCoordinates
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.Matrix
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.MatrixSpecialisation
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.AdicSymplecticBasis
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.TateModuleSymplecticBasis
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TorsionSpecialisation
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.SameReduction
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Chow
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ConjugateUniformisation
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.SteinitzEmbeddings
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.BettiCoordinates
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GaloisBettiMatrices
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilFiniteField
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ConstructionWitness
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Basic
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ConjugationIsometry
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilTheorems
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Rigidity
import Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.RiemannForm
import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AlgebraicFibre

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.VersalFamily

theorem cover_holds : LCover := cover coords (cone coords) (openProj coords)
theorem type_holds : LType := type abelianScheme_fibre_properties kernelCard
theorem open_holds : GoodLocusOpen₂ := opn type_holds
theorem univ_holds : VersalFamilyExists := univ (locus open_holds invariant) cover_holds
theorem versal_holds : LVersal := versal coords invariant
theorem wp_holds : WeilPairingValuePasses := wp pairExists pairBase
theorem meet_holds : MeetIffSameReduction := meet coords val on
theorem chow_holds : ChowLatticeMapIsHomomorphism := chow linear

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem formChange_holds : LFormChange ℓ := formChange ℓ (lift ℓ)
theorem formMove_holds : LFormMove ℓ := formMove ℓ wp_holds (lift ℓ)
theorem tate_holds : TateModuleSymplecticBasis₂ ℓ := tate ℓ (lift ℓ) (formChange_holds ℓ) (symplectic ℓ)
theorem special_holds : LSpecial ℓ := special ℓ (lift ℓ)
theorem bettiCoord_holds : LBettiCoord ℓ := bettiCoord ℓ (lift ℓ)
theorem galBetti_holds : LGalBetti ℓ := galBetti ℓ abelianScheme_fibre_properties (lift ℓ) (special_holds ℓ) (bettiCoord_holds ℓ)
theorem red_holds : SpecialisationMatrixExists ℓ := red ℓ abelianScheme_fibre_properties on val (lift ℓ) (special_holds ℓ) (formMove_holds ℓ) (formChange_holds ℓ)
theorem witness_holds : HWitness ℓ := witness ℓ univ_holds abelianScheme_fibre_properties type_holds (tate_holds ℓ) coords on (red_holds ℓ) (galBetti_holds ℓ)
theorem basic_holds : HBasic ℓ := basic ℓ coords on meet_holds (thetaConj ℓ abelianScheme_fibre_properties coords on conjugateUniformisation_holds linear wp_holds)
theorem weil_holds : WeilFrobeniusTheorems ℓ := weil ℓ abelianScheme_fibre_properties on val (lift ℓ) (special_holds ℓ) (weilFinite ℓ)
theorem rigid_holds : HRigid ℓ := rigid ℓ abelianScheme_fibre_properties on (lift ℓ) linear chow_holds aut
theorem pairing_holds : HPairing ℓ :=
  pairing ℓ abelianScheme_fibre_properties on (lift ℓ) (special_holds ℓ) (formMove_holds ℓ) (formChange_holds ℓ) (bettiCoord_holds ℓ)
theorem algebraic_holds : HAlgebraic ℓ := algebraic ℓ abelianScheme_fibre_properties on (lift ℓ)

end AbelianMotives.ClassicalResults₂.VersalFamily
