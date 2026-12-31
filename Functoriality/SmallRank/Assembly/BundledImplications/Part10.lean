import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Functoriality.SmallRank.Assembly.BundledImplications.Part04
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open UnitaryLift (cP)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.strongMultiplicityOneSplit_holds₃ : StrongMultiplicityOneSplit := by
  intro E _ _ A B h1 h2
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  obtain ⟨c, tg⟩ := (BundledImplications.L.BundledAutomorphicImplications.Top.tGx hGA1) E (Or.inr inferInstance)
  refine EulerProductPoleOrder.core I (fun π hπ => (h1 π hπ).1) (fun π hπ => ?_) ?_
  · obtain ⟨u, φ, hφ⟩ := h1 π hπ
    exact ((BundledImplications.L.BundledAutomorphicImplications.Top.cls hGA1) E c tg.1 (CyclicBaseChange.exI φ) ((BundledImplications.L.BundledAutomorphicImplications.Top.invI hGA1) E φ) π u).1 hφ
  · filter_upwards [h2] with w hw hs
    refine hw ?_
    have e : AutomorphicTensorProduct.cv w = AutomorphyLiftingStatement.conjPlace E w := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w
    intro h
    exact hs (e.trans h)
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.twistAux₂ : CuspFormTwists₂ := fun E _ _ W =>
  ⟨fun N hN l a Pi ha hc hC => TwistInfinitesimalCharacter.twist_infChar_and_satake_conj (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1) W hN l a Pi ha hc hC,
    fun a b μ l S lA lB lam A B hμ hS hA hB hl => TwistInfinitesimalCharacter.exists_twist_isobaric_sum (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1) W a b μ l S lA lB lam A B hμ hS hA hB hl⟩
end UnitaryTraceFormula
end
