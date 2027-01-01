import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.TowerDefs


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Mod Pt)
open AbsoluteGrothendieck.L0 (GaussField₂ form)
variable (p : ℕ) [Fact p.Prime]

def SmallSubgroupCleanQuotientRankGeThree : Prop := ∀ X : Ctx p, ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧
    ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ N → AnyGenusAbelChow.N3 X V

variable {p}
def IsEv {X : Ctx p} {M : Mod X} (z : Pt M) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (y : Fin (M.d + 1) → Ω)
    (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] Ω) : Prop :=
  (∀ φ : ContinuousPadicComplexHoms p M.V, (φ : M.V → ℂ_[p]) ∈ HomsOfWeight₂ p X.ρ M.V 0 → 𝒴 φ = 0) ∧
    ∀ (j : Fin (M.d + 1)) (φ : ContinuousPadicComplexHoms p M.V), (∀ v : M.V, (φ : M.V → ℂ_[p]) v = form (z.c j) (M.ab v)) → 𝒴 φ = y j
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

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower
