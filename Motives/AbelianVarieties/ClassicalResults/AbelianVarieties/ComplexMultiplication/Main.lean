import Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.VersalFamilies.Main
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.DoubleCentraliser
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.ApproximateSolutions
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TraceForm
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.CMType
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.ConjugationIdeals
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.UnimodularFactor
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.FrobeniusDensity
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorusTorsion
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorsionTateModule
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.IsogenyToConjugate
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.FrobeniusShimuraTaniyama
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.OpenSubgroup
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Conjugate
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.CanonicalLiftFrobenius
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.LieTangentSpace
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.BaseChange
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.RelativeFrobenius
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Models
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.HomomorphismDescent
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.HomomorphismExtension
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.ConjugateMembers
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.IntegralTrace
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.FrobeniusReduction
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.UnramifiedKernel
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.ReductionInjective


namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication

theorem descend_holds : LDescend := lDescend lModel
theorem reduce_holds : LReduce := lReduce lModel descend_holds

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem complexMultiplicationInputs_holds : VersalFamilyInputs ℓ :=
  ⟨VersalFamily.coords, VersalFamily.abelianScheme_fibre_properties, VersalFamily.on, VersalFamily.lift ℓ, VersalFamily.special_holds ℓ, VersalFamily.val, VersalFamily.meet_holds, VersalFamily.linear, VersalFamily.chow_holds, VersalFamily.aut⟩
theorem transport_holds : FTransport ℓ := fTransport ℓ VersalFamily.aut
theorem isogeny_holds : FIsogeny ℓ := fIsogeny ℓ aKernel aCentre aType
theorem frobenius_holds : FFrobenius ℓ := fFrobenius ℓ (isogeny_holds ℓ) aTrace
theorem open_holds : OpenSubgroupActsThroughFrobeniusLift ℓ := fOpen ℓ aCentre
theorem conj_holds : ComplexMultiplicationConjugate ℓ := hConj ℓ (complexMultiplicationInputs_holds ℓ) lConjHom lLie
theorem trace_holds : HTrace ℓ := hTrace ℓ (complexMultiplicationInputs_holds ℓ) lModel reduce_holds lFrob
theorem frobRed_holds : HFrobRed ℓ := hFrobRed ℓ (complexMultiplicationInputs_holds ℓ) lModel reduce_holds lFrob
theorem etale_holds : HEtale ℓ := hEtale ℓ (complexMultiplicationInputs_holds ℓ) lModel reduce_holds lLie

theorem conjugate_holds : HConjugate ℓ :=
  hConjugate_of ℓ (transport_holds ℓ) (fConjugate ℓ (isogeny_holds ℓ) (frobenius_holds ℓ) (open_holds ℓ) aDense aTrace aIdeal)
    (conj_holds ℓ) (trace_holds ℓ) (VersalFamily.pairing_holds ℓ)

theorem frobLift_holds : HFrobLift ℓ :=
  hFrobLift_of ℓ (fLift ℓ (transport_holds ℓ) (frobenius_holds ℓ) aUnimodular) (conj_holds ℓ) (trace_holds ℓ) (VersalFamily.pairing_holds ℓ)
    (frobRed_holds ℓ) (etale_holds ℓ)

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
