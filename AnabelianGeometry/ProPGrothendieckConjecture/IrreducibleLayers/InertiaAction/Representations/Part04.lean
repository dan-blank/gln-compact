import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.Unipotent

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {N E ι κ : Type} [Group N] [TopologicalSpace N] [Pf N] [Group E] [TopologicalSpace E] [Pf E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {ξ : (E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {q : N →ₜ* E} {c : Multiplicative ℤ_[p] →ₜ* N} {η : N →* ℤ_[p]ˣ} {J : Subgroup N} {ρ : N →* Matrix ι ι ℚ_[p]} {ρ' : N →* Matrix κ κ ℚ_[p]}
variable (ζ q c η J) in
def isPadicKernelExtension : Prop := IsSemisimplePoint ζ ∧ Function.Surjective q ∧ (∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ (∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (η x * s))) ∧ (q x = 1 → x ∈ J) ∧ (x ∈ J → η x = 1)) ∧ (∃ x, ¬ IsOfFinOrder (η x)) ∧ Continuous η ∧ ζ (ch η) = 1
variable (k1 : K1) (k2 : K2) (H : isPadicKernelExtension ζ q c η J) (r : Continuous ρ)
include H r
include k1 k2
end ProPGrothendieck.IR.J2
