import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.PullbackForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.TransportClusters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois (Up.L0.Rad)
variable (p : ℕ) [Fact p.Prime]

open Classical in
def ClassesOfPoint : Prop := ∀ (X : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Ctx p) (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (z : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt M),
    (∃ x w i0, EigBasis p z.β z.T x w ∧ x i0 = 0 ∧ dd z.β M.δ (w i0) = PowerSeries.X ∧
      ∀ i, i ≠ i0 → dd z.β M.δ (w i) = 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖z.β a‖) ∧
    (∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) ∧
    (∃ XX, z.Reps XX) ∧ (∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R) ∧
    (∀ v ∈ M.up.V, dd z.β M.δ (fun r => onZ z.G.io z.β (M.D v r)) = es (z.β (M.ab (X.pr v))) - 1) ∧
    (∀ x, FiniteDimensional z.G.CC (z.K x) ∧
      (∀ w, w ∈ z.K x ↔ IsEig z.β z.T x w ∧ dd z.β M.δ w = 0) ∧
      Module.finrank z.G.CC (Eig z.β z.T x) = z.m x + Module.finrank z.G.CC (z.CuspSections₂ x) + (if Eqv z.β 0 x then 1 else 0) ∧
      (∀ x', Eqv z.β x x' → z.m x' = z.m x ∧ z.eta x' = z.eta x) ∧ ∀ δ : z.G.De, z.m (δ.1 x) = z.m x) ∧
    (∃ U, z.Grp U ∧ ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u →
      ∀ x, z.m (z.G.io (chi p u) * σ x) = z.m x) ∧
    ∀ x, z.Cl x → z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧ (∀ k, ∑ j, z.G.θ j * z.E x j k = 0) ∧
      (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → ∀ k, z.G.frm c (fun i => z.eta x i k) = 0) ∧
      (z.eta x = 0 → ∀ σ : z.G.De, Eqv z.β x (σ.1 x) → σ.1 x = x) ∧
      ∃ (L : Subfield z.G.CC) (x0 : z.G.CC) (F : Polynomial z.G.CC), GaussFieldAbelConverse.GenOver z.G.FF L x0 F ∧
        F.natDegree < M.R ∧ (∀ σ : z.G.De, (∀ a ∈ L, σ.1 a = a) ↔ Eqv z.β x (σ.1 x)) ∧ ∀ i k, z.eta x i k ∈ L

open Classical in
def CuspStatement : Prop := ∀ (X : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Ctx p) (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X),
    (∃ (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V), MarkSys p α β y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y) ∧
    ∀ (g n : ℕ) (α β : Fin g → M.up.V) (y : Fin n → M.up.V), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y →
      2 * g = M.R + 1 ∧ M.FreeModuleRank₂ = M.R + n ∧ n = M.V.index * X.P.n ∧
      SurfSys p M.V g (fun i => ⟨X.pr (α i), (M.hV _).1 (α i).2⟩) (fun i => ⟨X.pr (β i), (M.hV _).1 (β i).2⟩) ∧
      (∀ f, (y f : X.P.F) ∈ Up.L0.Rad X.P.x) ∧
      M.C = Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (y f)) ∧
      LinearIndependent (padicIntMvPowerSeries p M.h) (fun f => M.D (y f)) ∧
      ∀ z : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt M, ∃ (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.P.F) (H : Subgroup (padicInertiaSubgroup p))
        (xc : Fin n → z.G.CC) (w : Fin n → Fin M.FreeModuleRank₂ → PowerSeries z.G.CC), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
        (∀ f, xc f = ∑ j, z.G.θ j * z.G.io (a f j)) ∧ (∀ f r, w f r = onZ z.G.io z.β (M.D (y f) r)) ∧
        (∀ f, ∀ σ : X.P.H0, (σ : padicInertiaSubgroup p) ∈ H → t f σ ∈ M.up.V ∧
          X.P.ρ σ (y f) ∈ Cyc (t f σ * y f * (t f σ)⁻¹) ∧
          M.D (X.P.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.up.ab (t f σ))) • M.D (y f) ∧ ∀ j, form (z.c j) (M.up.ab (t f σ)) =
            chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a f j - a f j) ∧
        (∀ f, w f ∈ z.K (xc f) ∧ z.eta (xc f) = 0) ∧ LinearIndependent (PowerSeries z.G.CC) w ∧
        z.C = Submodule.span (PowerSeries z.G.CC) (Set.range w) ∧
        (∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ →
          z.Cv ψ = Submodule.span z.G.CC (Set.range fun f r => val z.β ψ (w f r)) ∧
          (ψ ≠ 1 → LinearIndependent z.G.CC fun f r => val z.β ψ (w f r))) ∧
        ∀ x, z.CuspSections₂ x = Submodule.span z.G.CC {v | ∃ f, Eqv z.β (xc f) x ∧ v = es (x - xc f) • w f} ∧
          Module.finrank z.G.CC (z.CuspSections₂ x) = (Finset.univ.filter fun f => Eqv z.β (xc f) x).card ∧
          (∀ v ∈ z.K x, ∀ c : PowerSeries z.G.CC, c ≠ 0 → c • v ∈ z.C → v ∈ z.CuspSections₂ x) ∧
          (∀ k, z.CuspSections₂ x ≤ z.CuspValuedAtTorsionSections k x ∧ z.CuspValuedAtTorsionSections k x ≤ z.CuspValuedAtZeroSections x) ∧
          ∀ v : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC, (∀ r, Hol z.β (v r)) → dd z.β M.δ v = 0 →
            (∃ c : PowerSeries z.G.CC, c ≠ 0 ∧
              c • (ThetaConnection z.T v - (1 + PowerSeries.C x * PowerSeries.X) • v) ∈ z.C) →
            ∃ v0 ∈ z.K x, ∃ c : PowerSeries z.G.CC, c ≠ 0 ∧ c • (v - v0) ∈ z.C

def KernelClassesInvariant : Prop := ∀ (X : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Ctx p) (M M' : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (z : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ (y : z.G.CC)
      (K C : Submodule z.G.CC (Fin M'.FreeModuleRank₂ → PowerSeries z.G.CC)),
    K = KK (fun a => z.β (π a)) (M'.up.LineGradedSenMatrix z.G fun a => z.β (π a)) M'.δ y →
    C = (Submodule.span (PowerSeries z.G.CC) ((fun (v : X.P.F) (r : Fin M'.FreeModuleRank₂) =>
      onZ z.G.io (fun a => z.β (π a)) (M'.D v r)) '' (Up.L0.Rad X.P.x : Set X.P.F))).restrictScalars z.G.CC →
    Module.finrank z.G.CC K = Module.finrank z.G.CC (z.K y) ∧
      Module.finrank z.G.CC ↥(K ⊓ C) = Module.finrank z.G.CC (z.CuspSections₂ y)

def TransportPreservesMultiplicity : Prop := ∀ (X X1 : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Ctx p) (M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X) (M1 : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X1) (z : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt M) (z1 : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt M1) (t : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Tr z z1)
    (x : z.G.CC), z1.m (t.map x) = z.m x ∧ (z.Cl x → ∀ i l,
      z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
