import Functoriality.TensorProducts.Statements.IntermediateStatements
import Functoriality.Statements.PadicGroups.LocalLanglands.EssentiallySquareIntegrable
import Functoriality.Statements.LocalFields.Transport.Defs
import Functoriality.Statements.Statements.LocalLanglands.HarrisTaylorLocalFields
import Functoriality.Statements.LocalFields.Transport.PushPull
import Functoriality.Statements.Statements.CompletedLFunctions.Statement
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
import Functoriality.Statements.LFunctions.CompletedLFunctions.SumsOfFamilies
import Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductNonvanishing
import Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Functoriality.Statements.LFunctions.CompletedLFunctions.GammaProductConstants
import Functoriality.Statements.LFunctions.CompletedLFunctions.Gluing
import Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Functoriality.Statements.LFunctions.EpsilonFactors.HeckeProductFormula
import Functoriality.Statements.LFunctions.EpsilonFactors.LocalShape
import Functoriality.TensorProducts.JacquetIntegral.Defs
import Functoriality.Statements.PadicGroups.ParabolicInduction.SphericalLine
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import Functoriality.TensorProducts.GlobalIntegral.Main
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Functoriality.AdmissibleClasses.ExactLifts.Defs
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (WhittakerFamily)
open CyclicBaseChange.C (ArchEntireContinuation IAb OrderLeInCriticalStrip)
open SolubleTowers.N (wS IndS CharacterSystemRestriction IsExactInduction IsExactBaseChange₂ AIx BCx)
open AdmissibleField.In (isobaricFamily ResInf)
structure Cls (𝒞 : Fld → Prop) : Prop where
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒞 k → SolubleTowers.PrimeCyclicTowerLe n k K → 𝒞 K
  tp : ∀ (k : Fld) [NumberField k], 𝒞 k → SolubleTowers.N.TPx k
  span : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)
  isobaricMultisetCondition : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ (A : Isob k) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k)),
    LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
  xc : Cyc fun k k' _ _ _ _ _ _ C => 𝒞 k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
    (WBC C.le A A' → IsExactBaseChange₂ k' A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsExactInduction k A' A)
  tmp : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ σ : CF k, σ.f.Unitary → (∃ u, Cu (localComponentClass σ.f u)) → ∀ v, ∀ a ∈ σ.f.par (ptV k v), a.2 = 0
variable (𝒞 : Fld → Prop)
end AdmissibleClasses.E
