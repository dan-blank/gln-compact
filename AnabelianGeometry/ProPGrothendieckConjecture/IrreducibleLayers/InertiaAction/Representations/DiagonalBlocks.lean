import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module LinearMap
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj)
section
variable {C G V W : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]
def diagonalBlockMap : End C W × C →ₗ[C] End C (W × C) := ⟨⟨fun a => a.1.prodMap (a.2 • .id), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
def v2N : W × Dual C W →ₗ[C] End C (W × C) := ⟨⟨fun a => ((snd C W C).smulRight a.1).prod (a.2 ∘ₗ fst C W C), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
@[simp] theorem v2_D (a) (w : W × C) : diagonalBlockMap a w = (a.1 w.1, a.2 * w.2) := rfl
@[simp] theorem v2_N (a) (w : W × C) : v2N a w = (w.2 • a.1, a.2 w.1) := rfl
variable [Group G] {ρ : G → End C W} {v : G → W}
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {O : OpenSubgroup X.F} {V W Q : Type} [AddCommGroup V] [Module ℂ_[p] V] [AddCommGroup W] [Module ℂ_[p] W]
  [AddCommGroup Q] [Module ℂ_[p] Q] {c c' : X.F → V} {d d' : X.F → W} {ρ : X.F → End ℂ_[p] W} {σ : X.F → End ℂ_[p] V}
variable (hp : p ≠ 2) (k3 : K3)
include hp k3
omit hp k3
end ProPGrothendieck.IR.J2
