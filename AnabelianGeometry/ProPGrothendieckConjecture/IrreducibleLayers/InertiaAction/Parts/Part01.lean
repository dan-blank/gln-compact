import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology FreeAbelianGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {Γ A M : Type} [Group Γ] [Ring A] [AddCommGroup M] [Module A M] (φ : Γ →* A)
def isTwistedCocycle (c : Γ → M) : Prop := ∀ s t, c (s * t) = c s + φ s • c t
variable {φ} {c c' : Γ → M}
end
section
variable {I A M : Type} [Fintype I] [DecidableEq I] [Ring A] [AddCommGroup M] [Module A M] {φ : FreeGroup I →* A}
def tmF (D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)) : Prop := isTwistedCocycle ofMulHom D ∧ ∀ i, D (.of i) = Pi.single i 1
variable {D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)} (hD : tmF D)
include hD
end
section
variable {p : ℕ} [Fact p.Prime] {I G : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G] (π : FreeGroup I →* G) (r : FreeGroup I)
variable (p) in
def isOneRelatorPresentation : Prop := DenseRange π ∧ π r = 1 ∧ (∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) ∧
  ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ μ : FreeGroup I →* D, μ r = 1 → ∃ t : G →* D, IsLocallyConstant t ∧ t.comp π = μ
variable {π r}
variable [Pf G] (P : isOneRelatorPresentation p π r) {D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)} (hD : tmF D) (v : G →* G)
include P hD
end
end ProPGrothendieck.IR.J2
