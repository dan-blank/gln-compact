import Reciprocity.AllWeights.Assembly.MainTheorems.PeriodRingsAndGalois
import Reciprocity.AllWeights.Assembly.MainTheorems.AllTransferTheorems
import Functoriality.AdmissibleClasses.StrongArtin.Statement
import Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Main
import Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Main
import Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.ExtendedMatrices
import Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodFlag
import Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.GradedPeriods
import Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PureExtension
import Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.InducedFrame
import Reciprocity.LocalLanglands.Compatibility.ExistenceOfDatum
import Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.SemistablePlaces
import Results.Fronts.TransfersAndConsequences
import Reciprocity.FontaineMazur.Conclusions.Parameters
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Results.Clauses.IntegralRepresentations.Main
import Results.Clauses.SecondPart
import Results.Clauses.AbelianVarieties.Assembly.Main
import Results.Clauses.AbelianVarieties.Assembly.MainFromFaltings
import Results.Clauses.AbelianVarieties.Assembly.GeometricTheorems
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.FromTransfers

set_option autoImplicit false

namespace Collection.Top

theorem transfers : GeneralLinearForms.AdelicTransferComparison.Transfers := ReciprocityAllWeights.transfers

theorem reciprocity : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity ∧ ReciprocityAllWeights.CorrespondenceIsUnique ∧ ReciprocityAllWeights.GaloisAwayFromEll.AwayFromEll ∧
    ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic ∧ ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted ∧ ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces :=
  ReciprocityAllWeights.MainTheorems₅.reciprocity.2 (Collection.AutomorphicMainTheorems.reciprocity_existence_of_transfers transfers)

theorem semistablePlaces : ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs fun σ R P => ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAway σ R P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAbove σ R P :=
  ReciprocityAllWeights.LocalGlobalCompatibility.semistablePlaces reciprocity.1

theorem langlandsGroup : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ (∃ D : LocalLanglandsTheory.Datum, D.IsLanglands ∧ LocalLanglandsTheory.Compatibility D ∧ LocalLanglandsTheory.Correspondence D) ∧ LocalLanglandsTheory.Consequences :=
  ⟨LocalLanglandsTheory.localGlobal.1, LocalLanglandsTheory.ofClaim (GeneralLinearForms.Langlands.completedLFunctionComparison_of_transfers transfers)⟩

theorem abelianVarieties : MainClauses.AbelianCuspForms.Faltings → MainClauses.AbelianCuspForms.TheoremB 2 → MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields :=
  MainClauses.AbelianCuspForms.theorem1_of_faltings MainClauses.AbelianCuspForms.fromFermatFiles transfers

end Collection.Top
