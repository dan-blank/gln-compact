import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SmallSubgroupCleanQuotientRankGeThree : Prop := ∀ X : Ctx p, ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ N → AnyGenusAbelChow.N3 X V

structure In : Prop where
  ex : ClosedGroupDataExist₂ p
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
  ab : AnyGenusAbelChow.AbelRelationAnyGenus p
  chow : AnyGenusAbelChow.ChowFormAnyGenus p
  n3 : SmallSubgroupCleanQuotientRankGeThree p
  hi : OldEtaComponentsGrowthBound p
  x2 : OldEtaComponentsExtensionBound p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  w1 : DeterminantFactorization.WeightOneHomClosed p
  hii : SurfaceWeightOneVector p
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
  rank : TowerFormsPoints.RankFormula p
  tw : TwistedConjugationAction p
  finL : FiniteSetInFiniteExtension p

variable {p}
def IsEv {X : Ctx p} {M : Mod X} (z : Pt M) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω)
    (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω) : Prop :=
  (∀ φ : ContinuousPadicComplexHoms p M.V, (φ : M.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M.V 0 → 𝒴 φ = 0) ∧
    ∀ (j : Fin (M.d + 1)) (φ : ContinuousPadicComplexHoms p M.V), (∀ v : M.V, (φ : M.V → ℂ_[p]) v = form (z.c j) (M.ab v)) → 𝒴 φ = y j
def Free {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A) (y : ∀ l, Φ.J l → Φ.C 0) : Prop :=
  ∀ v ∈ Φ.V 0, (∀ l, Φ.nF l v (y l) = y l) → v = 1
def PP {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK)
    (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F) : Prop :=
  (∃ m1, ∀ m, m1 ≤ m → ∀ x : Φ.I m, Φ.PointTendsTo₃ m x (fun j => τ (f m j)) →
    (Φ.z 0).eta (Φ.x0 (Φ.ancestorZero m x)) = - (Φ.z 0).G.hy fun δ => (Φ.M 0).ab (q δ)) ∧
  ∃ x : Φ.I 0, Φ.LevelZeroEtaCoordinate x a a ≠ 0 ∧ ∀ i,
    (∀ j b, (Φ.z 0).G.frm ((Φ.z i).c j) (fun r => (Φ.z 0).G.hy (fun δ => (Φ.M i).ab (q δ)) r b) =
      - Φ.LevelZeroEtaCoordinate x a b * τ (f i j)) ∧
    ∀ 𝒴 : ContinuousPadicComplexHoms p (Φ.V i) →ₗ[ℂ_[p]] Φ.C 0, IsEv (Φ.z i) (fun j => τ (f i j)) 𝒴 →
      ∀ (l : X.F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p (Φ.V i)), IsHom p (Φ.V i) l →
        (∀ v : Φ.V i, (φ : Φ.V i → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
        ∀ b, (Φ.z 0).G.hy (fun δ => ![l (q δ)]) 0 b = - Φ.LevelZeroEtaCoordinate x a b * 𝒴 φ
def G0 (X : Ctx p) : Prop := 3 ≤ 2 * X.g + X.n ∧ 2 ≤ X.g ∧ NoStableNoncuspidalClass p X.ρ X.x
abbrev Kap (X : Ctx p) : Type 1 := (M0 : Mod X) → Pt M0 → Mod X → ℕ
variable (p)

def WeightZeroOneDecomposition : Prop :=
  (∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull →
    (∀ φ ∈ ContinuousPadicComplexHoms p M.V, ∃ la : Fin (M.d + 1) → ℂ_[p],
      (fun v : M.V => φ v - ∑ j, la j * form (z.c j) (M.ab v)) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ M.V 0)) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω), ∃! 𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω, IsEv z y 𝒴) ∧
    ∃ L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p], ∀ (g : ℕ) (G : GaussField₂ p g) (η : Fin M.h → G.CC),
      (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → G.frm c η = 0) → ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η) ∧
  ∀ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) →
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      ∀ c : ℂ_[p], (∀ u ∈ U, u • c = c) → ∃ a ∈ K, c = algebraMap (PadicAlgCl p) ℂ_[p] a

def LevelMatricesCocycle : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (S : Sc A) (l : ℕ),
    (∀ e ∈ S.E0, ∀ e' ∈ S.E0, S.N l (e * e') = S.N l e * (S.N l e').map fun c => gl e • c) ∧
    (∀ v ∈ S.V l, S.N l (SemidirectProduct.inl v) = 1) ∧
    (∀ e ∈ S.E0, (∀ i j, S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j) ∧
      (∀ i j, ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a) ∧
      (∀ y b, S.nv l e y (S.ι0 l b) = y (S.ι0 l b)) ∧
      ∀ y j, S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j) ∧
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
      ∀ e : ArithSemidirectProduct A, e.left ∈ S.V l → gl e ∈ U → e ∈ S.E0 ∧ S.N l e = 1) ∧
    (∀ v, SemidirectProduct.inl v ∈ S.E0 ↔ v ∈ S.V 0) ∧ S.V (l + 1) ≤ S.V l ∧ S.V l ≤ S.V 0 ∧
    IsOpen (S.V l : Set X.F) ∧ (∀ v ∈ S.V 0, ∀ w ∈ S.V l, v * w * v⁻¹ ∈ S.V l) ∧
    (∀ v ∈ S.V 0, ∀ v' ∈ S.V 0, ∀ y, S.nF l (v * v') y = S.nF l v (S.nF l v' y)) ∧ (∀ y, S.nF l 1 y = y) ∧
    (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) ∧
    (S.M l).R - 1 = (S.V l).relIndex (S.V 0) * ((S.M 0).R - 1) ∧ l ≤ (S.V l).relIndex (S.V 0) ∧
    p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) ∧
    Function.Injective (S.ι0 l) ∧ (∀ c, ‖S.φ0 l c‖ = ‖c‖) ∧ (∀ c, S.φ0 l ((S.z 0).G.io c) = (S.z l).G.io c) ∧
    ∀ j, S.φ0 l ((S.z 0).G.θ j) = (S.z l).G.θ (S.ι0 l j)

def ApproximantFamilyExists : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), (∀ S : Sc A, ∃ Φ : Fam A, Φ.toAp.toSc = S) ∧
    ∀ (Φ : Fam A) (W : Subgroup X.F), IsOpen (W : Set X.F) → ∃ l, Φ.V l ≤ W

def LimitPointProperties : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (l : ℕ),
    (∀ x : Φ.I l, Φ.IsEventuallyVisible₂ l x a → Φ.LevelZeroEtaCoordinate (Φ.ancestorZero l x) a a ≠ 0 → ∃ y ∈ Φ.VisiblePointLimits a l, Φ.PointTendsTo₃ l x y) ∧
    ∀ y ∈ Φ.VisiblePointLimits a l,
      (∀ e ∈ Φ.E0, ∀ (K : Type) [Field K] [Algebra (Qb p) K] (f : Φ.J l → K) (τ τ' : K →+* Φ.C 0),
        Φ.IsEmbeddingOverPadicAlgClosure₂ τ → (∀ j, τ (f j) = y j) →
        (∀ s : Qb p, τ' (algebraMap (Qb p) K s) = (Φ.z 0).G.io (algebraMap (Qb p) ℂ_[p] (gl e s))) →
        ∑ j, (Φ.z 0).G.θ j * τ' (f (Φ.ι0 l j)) = 0 → Φ.nv l e (fun j => τ' (f j)) ∈ Φ.VisiblePointLimits a l) ∧
      Algebra.trdeg (PadicAlgCl p) (RatioFieldOverAlgClosure p y) = 1 ∧ Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      (∃ j, y (Φ.ι0 l j) ∉ (Φ.z 0).G.C') ∧ ∑ j, (Φ.z 0).G.θ j * y (Φ.ι0 l j) = 0 ∧
      (∀ j, isAlgebraicOverSubfield (Φ.z 0).G.FF (y j)) ∧
      ∀ y' : Φ.J l → ℂ_[p], IsSpecializationOverAlgClosure p y y' → (∀ j, y' (Φ.ι0 l j) = 0) → y' = 0

def OrbitCountBound : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0),
    (∀ l m, l ≤ m → ∀ (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0), (∀ i, f i ∈ Φ.VisiblePointLimits a m) →
      (∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) → n < (Φ.M l).R) ∧
    (∀ (l n : ℕ) (f : Fin n → ∀ m, Φ.J m → Φ.C 0), (∀ i, Φ.Chain a (f i)) →
      (∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) → n < (Φ.M l).R) ∧
    ∀ y, Φ.Chain a y → Free Φ y → ∀ l, ∃ m1, ∀ m, m1 ≤ m →
      {x' : Φ.I l | ∃ x : Φ.I m, Φ.PointTendsTo₃ m x (y m) ∧ Φ.IsAncestor₃ x l x'}.ncard < (Φ.M 0).R
def TowerProperty : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (y : ∀ l, Φ.J l → Φ.C 0),
    Φ.Chain a y → Free Φ y → ∃ (T : Pre0 A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0),
      Φ.IsClosedTowerGeneratedByMatrixFamily T f ∧ Φ.MapsGeneratorsToChain₃ a T f τ ∧ ∀ l j, τ (f l j) = y l j
def TowerStabiliserGroup : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (T : Pre0 A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.IsClosedTowerGeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₃ a T f τ →
    Free Φ (fun l j => τ (f l j)) ∧ (∃ q, Φ.IsDecompositionLift₂ T τ q) ∧
    (∀ q, Φ.IsDecompositionLift₂ T τ q → ∀ l, ∃ W : Subgroup (Φ.z 0).G.De,
      (∀ σ, σ ∈ W ↔ Φ.Cov T τ σ (q σ) ∧ q σ ∈ Φ.V l) ∧ (Φ.z 0).G.HoldsOnOpenGaussSubgroup (· ∈ W) ∧ W.index < (Φ.M l).R ∧
      (∀ σ ∈ W, ∀ σ' ∈ W, q (σ * σ') = q σ * q σ') ∧
      ∀ (h : ℕ) (P : X.F → Fin h → ℤ_[p]), (∀ i, IsHom p (Φ.V l) fun v => P v i) →
        (Φ.z 0).G.IsContinuousHomOnOpenSubgroup fun σ => P (q σ)) ∧
    ∀ (l : ℕ) (y' : Φ.J l → Φ.C 0), Spec p (fun j => τ (f l j)) y' → y' ≠ 0 →
      ∑ j, (Φ.z 0).G.θ j * y' (Φ.ι0 l j) = 0 →
      ∃ (τ' : T.KK →+* Φ.C 0) (la : Φ.C 0), Φ.MapsGeneratorsToChain₃ a T f τ' ∧ ∀ j, y' j = la * τ' (f l j)
def TowerFieldIsUnionOfCurveFields : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∀ (Φ : Fam A) (a : Φ.J 0) (T : Pre A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0) (q : (Φ.z 0).G.De → X.F), Φ.IsClosedTowerGeneratedByMatrixFamily T.toPre0 f →
    Φ.MapsGeneratorsToChain₃ a T.toPre0 f τ → Φ.IsDecompositionLift₂ T.toPre0 τ q → PP Φ a T.toPre0 f τ q → T.Tower

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
end
