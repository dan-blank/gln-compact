import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.KernelPowers

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n}
variable {N : Type} [Group N] [TopologicalSpace N] [Pf N] {q : N →ₜ* X.E} {c : Multiplicative ℤ_[p] →ₜ* N} {k : ℕ} {U : Subgroup N} (sj : Function.Surjective q)
  (cq : ∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ ∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (X.χ (X.M.π (q x)) * s))) (gd : Gd q c k U) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : N →* Matrix ι ι ℚ_[p]} (cρ : Continuous ρ)
abbrev lh (ρ : N →* Matrix ι ι ℚ_[p]) : N →* End ℂ_[p] (ι → ℂ_[p]) := li.toMonoidHom.comp ρ
variable {ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (k1 : K1) (z : IsSemisimplePoint ζ) {Z : (End ℂ_[p] (ι → ℂ_[p]))ˣ} (ad : ∀ (l : Dual ℂ_[p] _) B, (ζ fun x => l (lh ρ x * B * lh ρ x⁻¹)) = l (Z * B * Z.inv))
end ProPGrothendieck.IR.J2
