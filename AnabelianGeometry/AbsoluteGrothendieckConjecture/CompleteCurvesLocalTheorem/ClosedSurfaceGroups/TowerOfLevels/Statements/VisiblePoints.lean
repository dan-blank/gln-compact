import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def visiblePointsOnCurve {X : Ctx p} (M : Mod X) (z : Pt M) : Prop :=
  ∃ (δ : ℕ) (Y : Fin δ → Fin (M.d + 1) → z.G.CC), 0 < δ ∧ δ < M.R ∧ IsGenericHyperplaneSection p z.G.θ Y ∧
      (∀ y, z.IsVisiblePoint₂ y ↔ y ≠ 0 ∧ ∃ (i : Fin δ) (la : z.G.CC), y = la • Y i) ∧
      ∀ y, z.IsVisiblePoint₂ y → ∀ XX, z.Reps XX → ∃ (g : Fin (M.d + 1) → Rat p y) (v : Rat p y),
        ∀ (φ : Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), z.IsVisiblePoint₂ y' →
        (∀ (j k : Fin (M.d + 1)) (r : Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (g j) * D k (φ v)

def isGaussFieldEmbedding {X : Ctx p} {M : Mod X} (z : Pt M) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (iK : K →+* ℂ_[p]) (HH : Type) [Field HH] [Algebra (GaussCompletion K M.d) HH]
    (D' : Fin (M.d + 1) → Derivation ℤ HH HH) (j : HH →+* z.G.CC) : Prop :=
  (∀ c, j (extensionConstHom K M.d HH c) = z.G.io (iK c)) ∧ (∀ l, j (extensionVar K M.d HH l) = z.G.θ l) ∧
  (∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧ ∀ a, j a ∈ L) ∧
  ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
    (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
    ∀ k a, j a ∈ L → j (D' k a) * z.G.θ k = D k (j a)

def hasAbelConverseData {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) : Prop :=
  ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K) (_ : CharZero K)
    (iK : K →+* ℂ_[p]), isDiscretelyValuedNorm K ∧ (∀ a, ‖iK a‖ = ‖a‖) ∧
  ∃ (HH : Type) (_ : Field HH) (_ : Algebra (GaussCompletion K M.d) HH)
    (_ : FiniteDimensional (GaussCompletion K M.d) HH) (_ : IsGalois (GaussCompletion K M.d) HH)
    (D' : Fin (M.d + 1) → Derivation ℤ HH HH) (j : HH →+* z.G.CC)
    (E : XX → Fin (M.d + 1) → Fin (M.d + 1) → HH) (yv : XX → Fin (M.d + 1) → HH) (ρ : XX → HH)
    (N : ℕ) (x : Fin N → Fin (M.d + 1) → K),
    isGaussFieldEmbedding z K iK HH D' j ∧ (∀ i a k, j (E i a k) = z.E i a k) ∧
    rawFormCoeffData K M.d HH D' (fun i : XX => ((z.m i : ℕ) : K)) E yv ρ x

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  ex : ClosedGroupDataExist₂ p
  hy : EtaExistsUnique p
  fn : FunAuxiliaryStatement p
  cl : ClassesOfPoint p
  pt : SectionGivesBlock₂ p
  ax : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants
  res : GaussFieldAbelConverse.RestrictionStatement
  ker : GaussFieldAbelConverse.DerivationKernelConstants
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : DifferentialOfCharacter p
  h1 : GaussFieldAbelConverse.TateTwistH1VanishingCp
  o1 : SenSplittingMarkedGroup.galoisDataGivesSenOperator
  pnt : Pnt_Cut p
  conj : ConjugationStatement p

variable {p}
variable (p)

def PadicPowers : Prop := ∀ (X : Ctx p) (y ν : X.F), (ν ∈ Cyc y ↔ ∃ h, IsPadicPower₃ p y h ν) ∧ (IsPadicPower₃ p y 0 ν → ν = 1) ∧
    ∀ (h : ℤ_[p]) (V : Subgroup X.F) (w : X.F → ℂ_[p]), IsPadicPower₃ p y h ν → IsOpen (V : Set X.F) → ContinuousOn w V →
      (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ e : ℕ, y ^ e ∈ V → ν ∈ V →
      (e : ℂ_[p]) * w ν = GaussFieldAbelConverse.zc p h * w (y ^ e)
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AnyGenusAbelChow
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def N3 (X : Ctx p) (V : Subgroup X.F) : Prop := ∀ M : Mod X, M.V = V → M.IsFull → 3 ≤ M.h
variable (p)

def AbelRelationAnyGenus : Prop := ∀ X : Ctx p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull → N3 X M.V →
    (∀ XX, z.Reps XX →
      ∃ (n : ℕ) (la : Fin n → ℂ_[p]) (μ : Fin n → M.B), ∀ j k, ∑ x ∈ XX, (z.m x : z.G.CC) * z.E x j k =
        ∑ c, z.G.io (la c * form (z.c j) (μ c) * form (z.c k) (μ c)) / z.β (μ c)) ∧
    (z.Level → ∀ y, z.IsVisiblePoint₂ y → Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1 ∧
      (∀ y' : Fin (M.d + 1) → z.G.CC, y' ≠ 0 → Spec p y y' → ∑ j, z.G.θ j * y' j = 0 → z.IsVisiblePoint₂ y' ∧ Spec p y' y) ∧
      ∀ XX, z.Reps XX → ∀ u : L0.Rat p y, (u : z.G.CC) ∉ z.G.C' → ∃ f : Fin (M.d + 1) → L0.Rat p y,
        ∀ (φ : L0.Rat p y →ₐ[ℂ_[p]] z.G.CC) (y' : Fin (M.d + 1) → z.G.CC), y' ≠ 0 →
        (∀ (j k : Fin (M.d + 1)) (r : L0.Rat p y), (r : z.G.CC) = y j / y k → φ r = y' j / y' k) →
        ∑ j, z.G.θ j * y' j = 0 → ∀ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC)
          (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (D : Fin (M.d + 1) → z.G.CC → z.G.CC), isLogDerivations (z.G.ext hL) D →
          (∀ r, φ r ∈ L) → ∀ j k,
            z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) * z.G.θ k = φ (f j) * D k (φ u))

def ChowFormAnyGenus : Prop := ∀ X : Ctx p, NoStableNoncuspidalClass p X.ρ X.x → ∀ (M : Mod X) (z : Pt M), M.IsFull → N3 X M.V →
    z.Level → ∃ δ Ch, δ < M.R ∧ IsChow p z δ Ch ∧
      (∃ c0 : ℂ_[p], c0 ≠ 0 ∧ MvPolynomial.rename Sum.swap Ch = MvPolynomial.C c0 * Ch) ∧
      (∀ δ' Ch', IsChow p z δ' Ch' → δ' = δ ∧ ∃ c : ℂ_[p], Ch' = MvPolynomial.C c * Ch) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ_[p] Ω] (t : Fin (M.d + 1) → Ω),
        (polynomialInSecondVariables p Ch t = 0 ↔ ∃ y, z.IsVisiblePoint₂ y ∧ ∀ y' : Fin (M.d + 1) → Ω, Spec p y y' → ∑ j, t j * y' j = 0) ∧
        (polynomialInSecondVariables p Ch t ≠ 0 → ∃ (c : Ω) (y : Fin δ → Fin (M.d + 1) → Ω), polynomialInSecondVariables p Ch t = linProd c y ∧
          ∀ y' : Fin (M.d + 1) → Ω, y' ≠ 0 →
            ((∃ i, ∃ la : Ω, y' = la • y i) ↔ ∑ j, t j * y' j = 0 ∧ ∃ y0, z.IsVisiblePoint₂ y0 ∧ Spec p y0 y'))

variable {p}
variable (p)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AnyGenusAbelChow
end
