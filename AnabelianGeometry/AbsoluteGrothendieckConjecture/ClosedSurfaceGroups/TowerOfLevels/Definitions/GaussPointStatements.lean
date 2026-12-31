import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SectionGivesBlock : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) ∧
    (z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
      (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
      ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) ∧ ∀ σ : isometricAutFixing A.H,
        z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)))

def NoUniversalUnramifiedNorm : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ y : X.F,
    (∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) →
    ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∀ l, IsHom p W l → l y = 0

def CofinalityStatement : Prop := ∀ (X : Ctx p) (M : ℕ → Mod X) (k : ℕ → ℕ),
    (∀ j, (M j).IsFull ∧ (∃ z : Pt (M j), z.Level) ∧ 1 ≤ k j ∧ (M j).IsModPowerKernel (k j) (M (j + 1)).V) →
    ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → ∃ j, (M j).V ≤ W

def LevelEtaRankOne : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), M.IsFull → z.Level → ∀ x, z.Cl x →
    (∃ (r : z.G.CC) (y : Fin M.h → z.G.CC), r ≠ 0 ∧ ∀ i k, z.eta x i k = r * y i * z.G.frm (z.c k) y) ∧
    ∀ Q : z.G.De → Prop, z.G.HoldsOnOpenGaussSubgroup Q → ∃ σ τ, Q σ ∧ Q τ ∧ LinearIndependent ℤ_[p] ![z.P x σ, z.P x τ]

def IsChow {X : Ctx p} {M : Mod X} (z : Pt M) (δ : ℕ)
    (Ch : MvPolynomial (Fin (M.d + 1) ⊕ Fin (M.d + 1)) ℂ_[p]) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) Ch (δ, δ) ∧
  (∀ f : MvPolynomial (Fin (M.d + 1)) ℂ_[p], MvPolynomial.rename Sum.inl f ∣ Ch → IsUnit f) ∧
  ∃ (c : z.G.CC) (y : Fin δ → Fin (M.d + 1) → z.G.CC), c ≠ 0 ∧ (∀ i, z.IsClosedVisible (y i)) ∧
    (∀ y', z.IsClosedVisible y' → ∃! i, ∃ la : z.G.CC, y' = la • y i) ∧ polynomialInSecondVariables p Ch z.G.θ = linProd c y

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InC : Prop where
  ex : ClosedGroupDataExist p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPoint p

variable {p}
variable (p)

variable {p}
variable (p)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W77
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def sc {X : Ctx p} {M : Mod X} (z : Pt M) (e : Fin (M.d + 1) → ℕ) : Pt M where
  c := fun l => (p : ℂ_[p]) ^ e l • z.c l
  c_wt := fun l => by
    have h := (z.scale ∅ (e l)).c_wt l
    simpa [Pt.scale] using h
  c_ind := by
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h := z.c_ind.units_smul fun l => Units.mk0 (p : ℂ_[p]) hp ^ e l
    convert h using 2 with l
    simp [Units.smul_def]
  G := z.G

def scS {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') (e : Fin (M.d + 1) → ℕ)
    (e' : Fin (M'.d + 1) → ℕ) (h : ∀ j, e' (s.ι j) = e j) : Step (sc z e) (sc z' e') where
  k := s.k
  hV := s.hV
  π := s.π
  hπ := s.hπ
  ι := s.ι
  hc := fun j a => by
    change form ((p : ℂ_[p]) ^ e' (s.ι j) • z'.c (s.ι j)) a = form ((p : ℂ_[p]) ^ e j • z.c j) (s.π a)
    rw [form_smul, form_smul, h, s.hc]
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

def cH {X : Ctx p} (M : Mod X) : ℝ := Classical.epsilon fun c : ℝ =>
  ∀ (z : Pt M) (M' : Mod X) (z' : Pt M') (s : Step z z'),
    ∀ᶠ N in atTop, ∀ x', (s.pt N).Cl x' → ∀ i j, ‖(s.pt N).eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + c)

def cj {X : Ctx p} {A : Arith X.toBase} (e : ArithSemidirectProduct A) (v : X.F) : X.F := e.left * A.ρ1 e.right v * e.left⁻¹
abbrev gl {X : Ctx p} {A : Arith X.toBase} (e : ArithSemidirectProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)


end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W77
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {X : Ctx p} {A : Arith X.toBase}
def IsEmbeddingOverPadicClosure₂ (T : Pre0 A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) : Prop :=
  ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)
def IsPt (T : Pre0 A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) : Prop :=
  IsEmbeddingOverPadicClosure₂ T G io ∧ io T.x ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io T.x) ∧
    G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ a, σ.1 (io a) = io (T.a (q σ) a)
end
variable (p)

def RankFormula : Prop := ∀ (X : Ctx p) (M : Mod X), M.R + 2 * M.V.index = M.V.index * (2 * X.g + X.n) + 1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.TowerFormsPoints
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80
export _root_.AbsoluteGrothendieck.W80 (IsometryFixesDerivationKernel)
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def EveryPointVisible : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M), 3 ≤ M.h → M.IsFull → z.Level → ∃ k0 : ℕ,
    ∀ (M' : Mod X) (z' : Pt M') (s : Step z z'), M'.IsFull → k0 ≤ s.k → s.Stab M.V → ∀ᶠ N in atTop,
      (∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), (s.pt N).Cl x1' → (s.pt N).Cl x2' →
        (s.pt N).HasClosedBlockPointAt x1' y → (s.pt N).HasClosedBlockPointAt x2' y → (s.scale N).Par x1' x1 → (s.scale N).Par x2' x2 →
        z.eta x1 = z.eta x2) ∧
      ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC), (s.pt N).Cl x' → (s.pt N).HasClosedBlockPointAt x' y → (s.pt N).IsClosedVisible y

section
variable {p}
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}
def tw (z' : Pt M') (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (y : Fin M'.h → z'.G.CC) (i : Fin M'.h) :
    z'.G.CC := ∑ i0, z'.G.zp (q (Pi.single i0 1) i) * γ (y i0)
end

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W80
end
