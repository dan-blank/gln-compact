import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part01
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Basic

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Classical in
def ClassesOfPoint : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M),
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β M.δ (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β M.δ (w i) = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) ∧
    (∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) ∧
    (∃ XX, z.Reps XX) ∧ (∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R) ∧
    (∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1) ∧
    (∀ x, FiniteDimensional z.G.CC (z.K x) ∧
      (∀ w, w ∈ z.K x ↔ IsEig z.β z.T x w ∧ dd z.β M.δ w = 0) ∧
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + Module.finrank z.G.CC (z.CuspSectionSpace x) + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.Cl x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.FormHasWeight₂ 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

def StepsExist : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (M : Mod X) (z : Pt M), (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A → ∀ k : ℕ,
    ∃ (M' : Mod X) (z' : Pt M') (s : Step z z'), s.k = k ∧ M'.IsFull ∧ (ClosedSurfaceGroupGalois.L0.Pt.Alg z') A ∧ (M.IsFull → s.Stab M.V)

def TransportPreservesMultiplicity : Prop := ∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (z : Pt M) (z1 : Pt M1) (t : Tr z z1)
    (x : z.G.CC), z1.m (t.map x) = z.m x ∧ (z.Cl x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k))

def TransportsAndPairsExist : Prop :=
  (∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (z : Pt M) (z1 : Pt M1) (y : Sym M M1) N, y.Lat z z1 N →
    ∃ t : Tr z z1, t.y = y ∧ t.N = N) ∧
  ∀ (X : Ctx p) (M : Mod X),
    (∀ v : X.F, M.IsFull → (∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) → ∃ y : Sym M M, y.Conj v) ∧
    (∀ (A : Arith X.toBase) (v : X.F) (σ : A.G1), M.IsFull → (∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) →
      ∃ y : Sym M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹) ∧
    ∀ z : Pt M,
      (∀ v ∈ M.V, ∀ δ : z.G.De, ∃ t : Tr z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧
        ∀ x, t.map x = δ.1 x + z.β (M.ab v)) ∧
      ∀ (M' M1 M1' : Mod X) (z' : Pt M') (z1 : Pt M1) (z1' : Pt M1') (s : Step z z') (s1 : Step z1 z1'),
        (∀ (t : Tr z z1) (y' : Sym M' M1') N', y'.σ = t.y.σ → (∀ v ∈ M'.V, y'.φ v = t.y.φ v) →
          y'.Lat z' z1' N' → s.Blk s1 N' → ∃ t' : Tr z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t') ∧
        (∀ (y' : Sym M' M1') N' (n : ℕ), y'.Lat z' z1' N' → s.Blk s1 N' → y'.Lat (s.pt n) (s1.pt n) N') ∧
        ∀ᶠ n in atTop, ∀ (t : Tr z z1) (t' : Tr (s.pt n) (s1.pt n)) (v : X.F), t'.y.Conj v →
          (s.scale n).Compat (s1.scale n) t t' → ∀ x' κ, (s.pt n).Cl x' → (s.scale n).Clu x' κ →
            (s1.scale n).Clu (t'.map x') (t.map κ)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0
