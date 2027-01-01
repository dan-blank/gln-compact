import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements

namespace AbsoluteGrothendieck.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TwistedConjugationAction : Prop := 3 ≤ p → ∀ (n : ℕ) (G : GaussField₂ p n) (U : Subgroup (padicInertiaSubgroup p)) (y : G.CC) (d : ℕ),
    IsOpen (U : Set (padicInertiaSubgroup p)) →
    (∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
      ∃ i j, i ≠ j ∧ G.io (chi p (u i)) * σ i y = G.io (chi p (u j)) * σ j y) → y = 0
def FiniteSetInFiniteExtension : Prop := ∀ (n : ℕ) (G : GaussField₂ p n) (S : Finset G.CC), finsetAlgebraicOver G.FF S →
    ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin n → G.CC → G.CC), (∀ s ∈ S, s ∈ L) ∧ isLogDerivations (G.ext hL) D ∧
      ∀ a ∈ L, a ∉ G.C' → ∃ k, D k a ≠ 0

structure In : Prop where
  ex : GenusZeroDataExist p
  emb : L0.EmbeddingStatement p
  hy : EtaExistsUnique p
  hyN : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  cl : ClassesOfPoint p
  stepEx : StepsExist p
  step : StepProperties p
  nc : FamilyContainsLevel p
  tr : TransportPreservesMultiplicity p
  pair : TransportsAndPairsExist p
  cof : CofinalityStatement p
  r1 : LevelEtaRankOne p
  ab : AbelRelationGenusZero p
  chow : ChowFormGenusZero p
  hi : OldEtaComponentsGrowthBound p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomWithCusps p
  hii : DeterminantFactorization.WeightOneFixedVector p
  pl : PencilGaussBound p
  link : ChowFormSupportEq p
  pts : ChowFormHyperplanePoints p
  dim : ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : BoundedFamilyUltralimitExists p
  lim : LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  pnt : Pnt_Cut p
  cuspCondition₂ : Cus_Cut p
  perf : TowerFormsPoints.PerfectnessStatement p
  rank : TowerFormsPoints.RankFormula p
  tw : TwistedConjugationAction p
  finL : FiniteSetInFiniteExtension p

variable {p}
def IsEv {X : Ctx p} {M : Mod X} (z : Pt M) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω)
    (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω) : Prop :=
  (∀ φ : ContinuousPadicComplexHoms p M.V, (φ : M.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M.V 0 → 𝒴 φ = 0) ∧
    ∀ (j : Fin (M.d + 1)) (φ : ContinuousPadicComplexHoms p M.V), (∀ v : M.V, (φ : M.V → ℂ_[p]) v = form (z.c j) (M.ab v)) → 𝒴 φ = y j
def StabilisersInCuspGroups₃ {X : Ctx p} {A : Arith X} (T : Pre0 A) : Prop :=
  ∀ O : Place (Qb p) T.KK, ∃ (c : Fin X.n) (t : X.F), ∀ e : T.E, (e : ArithSemidirectProduct₂ A).right = 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : ArithSemidirectProduct₂ A).left ∈ Cyc (t * X.x c * t⁻¹)
def Free {X : Ctx p} {A : Arith X} (Φ : Fam A) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ v ∈ Φ.V 0, (∀ l, Φ.nF l v (y l) = y l) → v = 1
def PP {X : Ctx p} {A : Arith X} (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  (∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₆ m x (fun j => τ (f m j)) →
    (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) = - (Φ.z 0).G.hy fun δ => (Φ.M 0).ab (q δ)) ∧
  ∃ x : Φ.I 0, Φ.EtaCoordsLevelZero x a a ≠ 0 ∧ ∀ i,
    (∀ j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
      - Φ.EtaCoordsLevelZero x a b * τ (f i j)) ∧
    ∀ 𝒴 : ContinuousPadicComplexHoms p (Φ.V i) →ₗ[ℂ_[p]] Φ.C 0, IsEv (Φ.z i) (fun j => τ (f i j)) 𝒴 →
      ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p (Φ.V i)), IsHom p (Φ.V i) l →
        (∀ v : Φ.V i, (φ : Φ.V i → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
        ∀ b, (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = - Φ.EtaCoordsLevelZero x a b * 𝒴 φ
def G0 (X : Ctx p) : Prop := X.g = 0 ∧ 3 ≤ X.n ∧ NoStableNoncuspidalClass p X.ρ X.x
abbrev Kap (X : Ctx p) : Type 1 := (M0 : Mod X) → Pt M0 → Mod X → ℕ
variable (p)

def WeightZeroOneDecomposition : Prop :=
  (∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull →
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ la : Fin (M.d + 1) → ℂ_[p],
      (fun v : M.V => φ v - ∑ j, la j * form (z.c j) (M.ab v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω), ∃! 𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω, IsEv z y 𝒴) ∧
    ∃ L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p], ∀ (g : ℕ) (G : GaussField₂ p g) (η : Fin M.h → G.CC),
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight 0 c → G.frm c η = 0) → ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η) ∧
  ∀ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) →
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      ∀ c : ℂ_[p], (∀ u ∈ U, u • c = c) → ∃ a ∈ K, c = algebraMap (PadicAlgCl p) ℂ_[p] a

def OrbitCountBound : Prop := ∀ (X : Ctx p) (A : Arith X), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0),
    (∀ l m, l ≤ m → ∀ (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0), (∀ i, f i ∈ Φ.VisibleLimitPoints₄ a m) →
      (∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) → n < (Φ.M l).R) ∧
    (∀ (l n : ℕ) (f : Fin n → ∀ m, Φ.J m → Φ.C 0), (∀ i, Φ.Chain a (f i)) →
      (∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) → n < (Φ.M l).R) ∧
    ∀ y, Φ.Chain a y → Free Φ y → ∀ l, ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₆ m x (y m) ∧ Φ.IsAncestor₆ x l x'}.ncard < (Φ.M 0).R
def CuspCondition : Prop := ∀ (X : Ctx p) (A : Arith X), NoStableNoncuspidalClass p X.ρ X.x → ∀ T : Pre0 A, StabilisersInCuspGroups₃ T
end
end AbsoluteGrothendieck.W77
