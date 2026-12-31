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
import Functoriality.TensorProducts.Statements.Joint
import Functoriality.TensorProducts.JacquetIntegral.Defs
import Functoriality.Statements.PadicGroups.ParabolicInduction.SphericalLine
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import Functoriality.TensorProducts.GlobalIntegral.Main
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Functoriality.AdmissibleClasses.ExactLifts.Defs
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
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
def WeakAutomorphicInductionBase : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => 𝒞 F → ∀ (m : ℕ) (hm : 2 ≤ m), m.Coprime 30 →
  ∃ (N : Fld) (_ : NumberField N) (Z : Finset (AutomorphicTensorProduct.Pl Q0)), GalOver F N ∧
    ∀ (k K' L' : Fld) [NumberField k] [NumberField K'] [NumberField L'] (h : F ≤ k) (a : k ≤ K') (b : k ≤ L') (n : ℕ),
      SolubleTowers.PrimeCyclicTowerLe n F k → IsTotallyComplex k → K' = K ⊔ k → L' = L ⊔ k → (∀ P hP, (PolarisedDeformation.pt Q0 P hP).v ∈ Z → Dec P ⊓ Gal k ≤ Gal N) →
      TypedCuspidalWeakInduction a L' m (by omega) Z fun σ => ∀ w, SplitIn b (und a w) ∨ (σ.loc w).Sph
def A5F : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => GalOver F L ∧ F.relfinrank K = 12 ∧ F.relfinrank L = 60 ∧
  (∃ s σ η, CycExt K L 5 s σ η) ∧ ∀ (k : Fld) [NumberField k] (n : ℕ), SolubleTowers.PrimeCyclicTowerLe n F k →
    (∀ g ∈ Gal F, ∃ a ∈ Gal L, a⁻¹ * g ∈ Gal k) ∧ ∃ Y : A5 k (K ⊔ k) (L ⊔ k), Y.c = X.c ∧
      ∀ (g : Gal k) (g' : Gal F), (g : G) = g' → Y.φ g = X.φ g'
def SimpleTypeTransport : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (m : ℕ) (u : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u m), 0 < m →
  (∀ (π : Cusp k (Fin m)) l, InC t (localComponentClass π u) l ↔ t.In (π.loc u) l) ∧
  ∀ w e, IsSplitCompletionIso (incl h) u w e → ∃ t' : SimpleTraceFormula.SimpleSupercuspidalType w m, ∀ a l, InC t' a l ↔ InC t (pull e.toRingHom a) l
def TypedFormInduction : Prop := ForAllAlternatingExtensions fun k K L _ _ _ X => 𝒞 k → IsTotallyComplex k → ∀ (m : ℕ) (hm : 2 ≤ m), m.Coprime 30 →
  ∃ Z, TypedCuspidalWeakInduction X.kK L m (by omega) Z fun _ => True
def T3 : Prop := ∀ 𝒞, Cls 𝒞 → A5F → SimpleTypeTransport → WeakAutomorphicInductionBase 𝒞 → TypedFormInduction 𝒞
end AdmissibleClasses.E
