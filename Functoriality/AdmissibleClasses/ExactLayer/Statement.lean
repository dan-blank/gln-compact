import Functoriality.AdmissibleClasses.IteratedClass.Towers
import Functoriality.AdmissibleClasses.MainClauses.Statement
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P.W
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS IsCharacterSystem Lvl Deep IsDisjointOver PrimeIndexedFunctionSystem AIx BCx)
open AdmissibleClasses.Q (CyclicAlternatingTower Tr IsRestrictedIterationField)
structure FieldClassClosure (𝒞 : Fld → Prop) : Prop where
  cm : ∀ (k : Fld) [NumberField k], IsCMField k → 𝒞 k
  anc : ∀ (K : Fld) [NumberField K], 𝒞 K → ∃ (F L : Fld) (_ : NumberField F) (_ : NumberField L), IsTotallyReal F ∧ F ≤ K ∧ K ≤ L ∧
    GalOver F L ∧ ∀ (k : Fld) [NumberField k], IsCMField k → F ≤ k → 𝒞 (L ⊔ k)
  rad : ∀ (K M : Fld) [NumberField K] [NumberField M], K ≤ M → 𝒞 K → 𝒞 M → ∃ (N : Fld) (_ : NumberField N), GalOver K N ∧ M ≤ N ∧
    ∀ E : Fld, K ≤ E → SolStep E N → 𝒞 E
structure Fr (𝒞 : Fld → Prop) : Prop extends FieldClassClosure 𝒞 where
  tp : ∀ (K : Fld) [NumberField K], 𝒞 K → ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), SolubleTowers.HasTensorProducts h
  t4 : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ π : UC K, CMBaseChange.IsTemperedAlmostEverywhere₃ {TotallyRealFunctoriality.ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
  span : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam K P hP)
  mix : ∀ (K K' : Fld) [NumberField K] [NumberField K'], K ≤ K' → 𝒞 K → 𝒞 K' → Tr K K'
def ExactLiftPropertiesOfFrame : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → ∀ 𝒞, Fr 𝒞 → MainClauseHypotheses 𝒞
end AdmissibleClasses.P.W
