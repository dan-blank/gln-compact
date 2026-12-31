import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.SurfaceGroupClasses.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section
namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure sc_B0 {X : Ctx p} (A : Arith X.toBase) where
  M : Mod X
  z : Pt M
  full : M.IsFull
  alg : (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A
  lev : z.Level
  n3 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → L1.N3 X V
  E0 : Subgroup (CrossedProduct A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  U0_le : U0 ≤ A.G1
  mem0 : ∀ e : CrossedProduct A, e ∈ E0 ↔ e.left ∈ M.V ∧ gl e ∈ U0
  law : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
    ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

structure sc_St {X : Ctx p} {A : Arith X.toBase} (b : sc_B0 A) where
  M : Mod X
  z : Pt M
  full : M.IsFull
  alg : (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A
  N : CrossedProduct A → Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  N_int : ∀ e ∈ b.E0, ∀ i j, ‖N e i j‖ ≤ 1
  N_eq : ∀ e ∈ b.E0, ∀ v ∈ M.V, cj e v ∈ M.V ∧ ∀ i, form (z.c i) (M.ab (cj e v)) =
    chi p (gl e) * ∑ j, N e i j * gl e • form (z.c j) (M.ab v)

def StableStepOfAnyDepthExists {X : Ctx p} {A : Arith X.toBase} (b : sc_B0 A) : Prop :=
  ∀ (L : sc_St b) (k : ℕ), 1 ≤ k → ∃ (L' : sc_St b) (s : Step L.z L'.z), s.k = k ∧ ∀ e ∈ b.E0, s.Blk s (L'.N e)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower.Sc
end
