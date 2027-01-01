import Mathlib
import AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover
import AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.OrderMultiplicative
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.LatticePrincipalIdealRing
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import AnabelianGeometry.Foundations.Curves.PointSplitting.ValuationRingLocalization
import AnabelianGeometry.Foundations.Curves.FunctionFieldData.Defs
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational
import AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.CongruenceApproximation
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.FixingSubgroupIndex
import AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.StableSubfield
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.PicardTorsionComparison
import AnabelianGeometry.Foundations.Analysis.Equidistribution.WeylCriterion
import AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PoleFiltration
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityExistence
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AbstractCalculus
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismGroups.PointwiseTopology
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FiniteAutomorphismOrder
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.ThreePointRigidity
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
import AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.QuasimodularAlgebraicity
import AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.LatticeNeighbours
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.G.SectionDatumSenTheory
abbrev M2 (l : ℕ) [Fact l.Prime] := Matrix (Fin 2) (Fin 2) ℂ_[l]
structure PicardTorsionBasis (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] where
  w : ℕ
  b : (Fin w → ℚ_[l]) →+ Pic k F
  ker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1
  rng : ∀ (x : Pic k F) (r : ℕ), l ^ r • x = 0 → ∃ v, b v = x
section D
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
def PicardTorsionBasis.mt (T : PicardTorsionBasis l Ω F) (f : Pic Ω F →+ Pic Ω F) : Matrix (Fin T.w) (Fin T.w) ℂ_[l] :=
  (epsilon fun M : Matrix (Fin T.w) (Fin T.w) ℚ_[l] => ∀ v, f (T.b v) = T.b (M *ᵥ v)).map (algebraMap ℚ_[l] ℂ_[l])
def PicardTorsionBasis.m (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F) := T.mt (Pic.push s)
abbrev PicardTorsionPairMatrix (T : PicardTorsionBasis l Ω F) := Matrix (Fin T.w) (Fin 2) ℂ_[l]
abbrev OnK (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) := PadicSections.V.ActsOnConstantsBy s g
def hh {R : Type} [CommRing R] (l j m : ℕ) (y z : R) : R := z * (z - y) ^ l ^ j * (z - 1) ^ (l ^ m - l ^ j)
structure Cv (l j m : ℕ) (y : Ω) (z w : F) : Prop where
  par : l.Prime ∧ l ≠ 2 ∧ 1 ≤ j ∧ j < m ∧ (l : Ω) ≠ 0 ∧ y ≠ 1 ∧ IsAlgClosed Ω ∧ PadicSections.V.IsCharZeroOrAlgOverFinite Ω
  gen : Transcendental Ω z ∧ IntermediateField.adjoin Ω {z, w} = ⊤ ∧ w ^ l ^ m = hh l j m (algebraMap Ω F y) z
def FixesBaseScalesFibre (z w : F) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (ξ : Ω) : Prop := OnK s g ∧ s.σ z = z ∧ s.σ w = algebraMap Ω F ξ * w
def ActsByTwistedInvolution (y : Ω) (z w : F) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (β : Ω) : Prop := OnK s g ∧ s.σ z * z = algebraMap Ω F y ∧
  s.σ w * w = algebraMap Ω F β * (s.σ z - 1) * (z - 1)
def Cor (a : Pic Ω F →+ Pic Ω F) : Prop := ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra Ω (E i)),
  (∀ i, IsFunField Ω (E i)) ∧ ∃ (p q : ∀ i, F →ₐ[Ω] E i) (c : Fin r → ℤ), ∀ (D : HDiv Ω F) (D' : ∀ i, HDiv Ω (E i)) (D'' : Fin r → HDiv Ω F),
    (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (p i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q i) (D' i) (D'' i)) → a (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ i, c i • D'' i)
variable (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l)
structure Ac (τ : Au l → ConstantPreservingAut₃ Ω F) : Prop where
  ff : IsAlgClosed Ω ∧ IsFunField Ω F ∧ ∀ c ∈ k.1, c ∈ j.range
  mul : ∀ σ σ', IsIsometryFixingField k σ → IsIsometryFixingField k σ' → (τ (σ * σ')).σ = (τ σ).σ * (τ σ').σ
  cst : ∀ σ, IsIsometryFixingField k σ → ∀ c, ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ j c' = σ (j c)
  smooth₅ : ∀ z, HoldsOnOpenSubgroup₂ fun σ => (τ σ).σ z = z
def Fx (J : Finset F) (s : ConstantPreservingAut₃ Ω F) : Prop := ∀ z ∈ J, s.σ z = z
def FrobeniusEigenRelationSubgroup (J : Finset F) : AddSubgroup (Pic Ω F) := AddSubgroup.closure {x | ∃ (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (f : ℕ) (D : HDiv Ω F),
  0 < f ∧ Fx J s ∧ OnK s g ∧ (∀ c, (‖j c‖ ≤ 1 ↔ ‖j (g c)‖ ≤ 1) ∧ (‖j c‖ ≤ 1 → ‖j (g c - c ^ l ^ (4 * f))‖ < 1)) ∧ D.deg = 0 ∧
    x = QuotientAddGroup.mk (HDiv.push s D - l ^ (2 * f) • D)}
def CommutatorNotUnipotent₂ (τ : Au l → ConstantPreservingAut₃ Ω F) (a : Pic Ω F →+ Pic Ω F) (P : Polynomial ℤ) : Prop := ∃ (p : ℕ) (σ σ' : Au l) (J : Finset F), p.Prime ∧ p ≠ l ∧ IsIsometryFixingField k σ ∧ IsIsometryFixingField k σ' ∧
  ∀ c : ℕ, ∃ (x : Pic Ω F) (N : ℕ), p ^ N • x = 0 ∧ Polynomial.aeval (a.toIntLinearMap : Module.End ℤ _) P x = 0 ∧
    p ^ c • ((((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x ∉ FrobeniusEigenRelationSubgroup j J
structure Lo (τ : Au l → ConstantPreservingAut₃ Ω F) (T : PicardTorsionBasis l Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : Prop where
  ac : Ac j k τ
  au : ∃ (n : ℕ) (s : Fin n → ConstantPreservingAut₃ Ω F), (∀ i, OnK (s i) 1) ∧ a = ∑ i, Pic.push (s i)
  cm : ∀ σ, IsIsometryFixingField k σ → T.m (τ σ) * T.mt a = T.mt a * T.m (τ σ)
  rk : Module.finrank ℂ_[l] (Module.End.eigenspace (Matrix.toLin' (T.mt a)) θ) ≤ 2
  ir : ∃ P : Polynomial ℤ, P.Monic ∧ P.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ ∧ CommutatorNotUnipotent₂ j k τ a P
def IsTwistedFamilyMember (τ : Au l → ConstantPreservingAut₃ Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) : Prop := ∃ (i m : ℕ) (y ξ : Ω) (z w : F) (ζ ζ' : ConstantPreservingAut₃ Ω F) (θ₀ : ℂ_[l]),
  Cv l i m y z w ∧ IsPrimitiveRoot ξ (l ^ m) ∧ IsPrimitiveRoot θ₀ (l ^ m) ∧ FixesBaseScalesFibre z w ζ 1 ξ ∧ FixesBaseScalesFibre z w ζ' 1 ξ⁻¹ ∧
  (∀ σ, IsIsometryFixingField k σ → ∃ g β, FixesBaseScalesFibre z w (τ σ) g β ∨ ActsByTwistedInvolution y z w (τ σ) g β) ∧
  if y = 0 then a = Pic.push ζ + Pic.push ζ' ∧ θ = θ₀ + θ₀⁻¹ else a = Pic.push ζ ∧ θ = θ₀
def ColumnsSpanEigenspace (T : PicardTorsionBasis l Ω F) (a : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l]) {d : ℕ} (B : Fin d → PicardTorsionPairMatrix T) : Prop :=
  (∀ i, T.mt a * B i = θ • B i) ∧ (∀ v, (T.mt a - θ • 1) ^ 2 *ᵥ v = 0 → T.mt a *ᵥ v = θ • v) ∧ ∀ v, T.mt a *ᵥ v = θ • v → ∃ c : Fin d → Fin 2 → ℂ_[l], v = ∑ i, B i *ᵥ c i
end D
def LocalMapsFromCorrespondences : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F X : Type) [Field Ω] [Field F] [Field X] [Algebra Ω F] [Algebra Ω X] (j : Ω →+* ℂ_[l]) (k : FinitePadicSubfield l)
    τ τ' (T : PicardTorsionBasis l Ω F) (T' : PicardTorsionBasis l Ω X) a a' (θ : ℂ_[l]) (N d : ℕ) (A : PicardTorsionPairMatrix T) (B : Fin d → PicardTorsionPairMatrix T') (ρ : Au l → M2 l), l ≠ 2 →
  Lo j k τ T a θ → IsTwistedFamilyMember k τ a θ → T.mt a * A = θ • A → Ac j k τ' → Cor a' → N ≠ 0 → ColumnsSpanEigenspace T' a' (N * θ) B →
  B ≠ 0 → (∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T'.m (τ' σ) * T'.mt a' = T'.mt a' * T'.m (τ' σ) ∧ ∀ n, T'.m (τ' σ) * B n = B n * ρ σ) →
  ∃ (J : Finset F) (J' : Finset X), ∀ g s s' (M : M2 l), OnK s g → OnK s' g → Fx J s → Fx J' s' →
    (∀ n, T'.m s' * B n = B n * M) → T.m s * A = A * M
end PadicSections.G.ArtinSchreierPicard
