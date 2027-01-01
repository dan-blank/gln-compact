import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AnyGenus.CuspClassStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

abbrev glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

def linAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : Fin (M.d + 1) → ℂ_[p]) : z.G.CC := ∑ j, z.G.θ j * z.G.io (a j)

abbrev fmAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (j : Fin (M.d + 1)) : X.F → ℂ_[p] := fun v => form (z.c j) (M.ab v)

def EptAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (q : z.G.De → X.F) (j k : Fin (M.d + 1)) : z.G.CC :=
  z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q δ)) i k

abbrev onAtEveryPrime {M : ModAtEveryPrime X} (z z1 : PtAtEveryPrime M) : PtAtEveryPrime M := ⟨z1.c, z1.c_wt, z1.c_ind, z.G⟩

def CuspCocycleIsCoboundaryAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (y : X.F) (α : Fin (M.d + 1) → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
    form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j

def IsCuspGeneratorAtLevelAtEveryPrime (M : ModAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) : Prop :=
  IsOpen (U : Set X.F) ∧ M.V ≤ U ∧ Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U ∧ y ∈ M.V ∧ M.ab y = 0

def FixAtEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) : Prop := ∀ a, a ∈ O.1 ↔ T.act e a ∈ O.1

inductive IsKernelChainAtEveryPrime (V : Subgroup X.F) : Subgroup X.F → Prop
  | refl : IsKernelChainAtEveryPrime V V
  | step (M : ModAtEveryPrime X) (k : ℕ) (W : Subgroup X.F) : IsKernelChainAtEveryPrime V M.V → M.IsFull → M.IsModPowerKernel k W → IsKernelChainAtEveryPrime V W

def SubAtEveryPrime {M M1 : ModAtEveryPrime X} (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (j : M1.B →ₗ[ℤ_[p]] M.B) (ι : Fin (M.d + 1) ≃ Fin (M1.d + 1))
    (φ : z.G.CC ≃+* z1.G.CC) : Prop :=
  M1.V ≤ M.V ∧ (∀ v ∈ M1.V, M.ab v = j (M1.ab v)) ∧ (∀ i a, form (z1.c (ι i)) a = form (z.c i) (j a)) ∧
  (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, φ (z.G.io a) = z1.G.io a) ∧ ∀ i, φ (z.G.θ i) = z1.G.θ (ι i)

def IsZeroWithClass₂AtEveryPrime (T : Pre0AtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p))
    (io : T.KK →+* z.G.CC) (x : z.G.CC) (q : z.G.De → X.F) : Prop :=
  ∑ j, z.G.θ j * io (g j) = 0 ∧ z.Cl x ∧ IsPtAtEveryPrime T M.V z.G io q ∧ z.eta x = - z.G.hy (fun δ => M.ab (q δ)) ∧
  (∀ k, ∃ w ∈ z.K x, ∀ i, ∑ r, W72.ev0 w r * z.G.zp (M.ab (M.b r) i) = z.G.hy (fun δ => M.ab (q δ)) i k) ∧
  ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → (∀ b ∈ B, σ (io b) = io b) →
    ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ M.V ∧ glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = (u : padicAbsGaloisGroup p) ∧
      (∀ a, σ (io a) = io (T.act e a)) ∧ z.G.io (chi p u) * σ x - x = - z.β (M.ab (e : ArithSemidirectProduct₂AtEveryPrime A).left)

def SclAtEveryPrime {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (zn : ℕ → PtAtEveryPrime M) (e : ℕ → Fin (M.d + 1) → ℕ) : Prop :=
  ∀ n j, (zn n).c j = (p : ℂ_[p]) ^ e n j • z.c j

def BaseAtEveryPrime (A : ArithAtEveryPrime X) (c : Fin X.n) (t y : X.F) (U : Subgroup X.F) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) : Prop :=
  IsCuspGeneratorAtLevelAtEveryPrime M c t y U ∧ z.Alg A ∧ (∀ f ∈ U, f * y * f⁻¹ ∈ M.V ∧ M.ab (f * y * f⁻¹) = 0) ∧
  (∀ w ∈ WeightOneHomomorphismsAtEveryPrime A U, w y = 0 → ∀ v ∈ M.V, M.ab v = 0 → w v = 0) ∧
  (∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z y α H ∧ z.m (linAtEveryPrime z α) = 1) ∧
  ∀ x, z.Cl x → z.eta x = 0 → ∃ f ∈ U, ∃ α H, CuspCocycleIsCoboundaryAtEveryPrime z (f * y * f⁻¹) α H ∧ z.m (linAtEveryPrime z α) = 1 ∧ Eqv z.β (linAtEveryPrime z α) x

end
variable (p)

structure InAtEveryPrime : Prop where
  h : TowerFormsPoints.InAtEveryPrime p
  emb : L0.EmbeddingStatement p
  eig : EigenvectorStatementAtEveryPrime p
  bc : BaseChangeStatement p
  dual : ClassDualityAtEveryPrime p
  pair : TransportsAndPairsExistAtEveryPrime p
  cof : CofinalityStatementAtEveryPrime p
  ce : ConstantClassPlane.ConstantClassDimensionBoundAtEveryPrime p
  vis : W80.EveryPointVisibleAtEveryPrime p
  r4 : W80.EigensectionValueClusterLimitAtEveryPrime p
  same : W80.CurveUniquenessAtEveryPrime p
  mult : W80.CoverMultiplicityFullLatticeAtEveryPrime p
  pointProperty : W80.EigensectionValuesAtZeroAtEveryPrime p
  step0 : W80.StepZeroStatementAtEveryPrime p
  dec : W77.WeightZeroOneDecompositionAtEveryPrime p
  cusp : W77.CuspConditionAtEveryPrime p
  pow : PadicPowersAtEveryPrime p
  cen : CentraliserPropertiesAtEveryPrime p
  span : TowerFormsPoints.AlgebraicFormsSpanAtEveryPrime p
  finL : TowerFormsPoints.FiniteSetInFiniteExtension p
  tw : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p
  gens : GeneratorsOpenStabiliserAtEveryPrime p
  perf : PerfectnessStatementAtEveryPrime p
  lim : TowerFormsPoints.LimitProperties
  c3 : TowerFormsPoints.HyperplanePointGivesBlockAtEveryPrime p
  c3y : L1.HyperplaneClassEigensectionValuesAtEveryPrime p
  c7p : L1.CuspClassesMultiplicityOneAtEveryPrime p
  ff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M],
    TowerFormsPoints.HyperplanePointsTendToPlace (Qb p) M ∧ TowerFormsPoints.OrbitCountBound (Qb p) M ∧ TowerFormsPoints.ConstantClassDimensionBound (Qb p) M

end

end AbsoluteGrothendieck.W82
