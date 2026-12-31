import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.Unipotent

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
variable {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {N : Type} [Group N] [TopologicalSpace N] [Pf N] (q : N →ₜ* X.E) (c : Multiplicative ℤ_[p] →ₜ* N) (k : ℕ) (U : Subgroup N)
def Gd : Prop := IsOpen (U : Set N) ∧ U.Normal ∧ (∀ s, c (ofAdd (p ^ k * s)) ∈ U) ∧ ∀ x ∈ U, q x = 1 → ∃ s, c (ofAdd (p ^ k * s)) = x
variable {q c k U} (sj : Function.Surjective q) (cq : ∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ ∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (X.χ (X.M.π (q x)) * s)))
variable (gd : Gd q c k U)
include gd
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : N →* Matrix ι ι ℚ_[p]} (cρ : Continuous ρ)
include cq cρ
end ProPGrothendieck.IR.J2
