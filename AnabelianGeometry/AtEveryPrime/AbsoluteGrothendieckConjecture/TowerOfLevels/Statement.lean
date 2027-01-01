import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Defs

namespace AbsoluteGrothendieck.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TwistedActionFiniteOrbitEqZeroAtEveryPrime : Prop := 2 ≤ p → ∀ (n : ℕ) (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (y : G.CC) (d : ℕ),
    IsOpen (U : Set (padicInertiaSubgroup p)) →
    (∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
      ∃ i j, i ≠ j ∧ G.io (chi p (u i)) * σ i y = G.io (chi p (u j)) * σ j y) → y = 0

structure InAtEveryPrime : Prop where
  ex : GenusZeroDataExistAtEveryPrime p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPointAtEveryPrime p
  stepEx : StepsExistAtEveryPrime p
  step : StepPropertiesAtEveryPrime p
  nc : FamilyContainsLevelAtEveryPrime p
  tr : TransportPreservesMultiplicityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  r1 : LevelEtaRankOneAtEveryPrime p
  ab : AbelRelationGenusZeroAtEveryPrime p
  chow : ChowFormGenusZeroAtEveryPrime p
  hi : OldEtaComponentsGrowthBoundAtEveryPrime p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCuspsAtEveryPrime p
  hii : DeterminantFactorization.WeightOneFixedVectorAtEveryPrime p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : DifferentialOfCharacterAtEveryPrime p
  pnt : Pnt_Cut_atEveryPrime p
  cuspCondition₂ : Cus_Cut_atEveryPrime p
  perf : TowerFormsPoints.PerfectnessStatementAtEveryPrime p
  rank : TowerFormsPoints.RankFormulaAtEveryPrime p
  tw : TwistedActionFiniteOrbitEqZeroAtEveryPrime p
  finL : FiniteSetInFiniteExtension p
variable {p}

def IsEvAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω)
    (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω) : Prop :=
  (∀ φ : ContinuousPadicComplexHoms p M.V, (φ : M.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M.V 0 → 𝒴 φ = 0) ∧
    ∀ (j : Fin (M.d + 1)) (φ : ContinuousPadicComplexHoms p M.V), (∀ v : M.V, (φ : M.V → ℂ_[p]) v = form (z.c j) (M.ab v)) → 𝒴 φ = y j

def StabilisersInCuspGroups₃AtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Cyc (t * X.x c * t⁻¹)

def G0AtEveryPrime (X : CtxAtEveryPrime p) : Prop := X.g = 0 ∧ 3 ≤ X.n ∧ NoStableNoncuspidalClass p X.ρ X.x

abbrev KapAtEveryPrime (X : CtxAtEveryPrime p) : Type 1 := (M0 : ModAtEveryPrime X) → PtAtEveryPrime M0 → ModAtEveryPrime X → ℕ
variable (p)

def WeightZeroOneDecompositionAtEveryPrime : Prop :=
  (∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull →
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ la : Fin (M.d + 1) → ℂ_[p],
      (fun v : M.V => φ v - ∑ j, la j * form (z.c j) (M.ab v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω), ∃! 𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω, IsEvAtEveryPrime z y 𝒴) ∧
    ∃ L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p], ∀ (g : ℕ) (G : GaussField₂ p g) (η : Fin M.h → G.CC),
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → G.frm c η = 0) → ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η) ∧
  ∀ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) →
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      ∀ c : ℂ_[p], (∀ u ∈ U, u • c = c) → ∃ a ∈ K, c = algebraMap (PadicAlgCl p) ℂ_[p] a

def CuspConditionAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0AtEveryPrime A, StabilisersInCuspGroups₃AtEveryPrime T

end

end AbsoluteGrothendieck.W77
