import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module Polynomial
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module ℂ_[p] W]
def li {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℚ_[p] →+* End ℂ_[p] (ι → ℂ_[p]) := Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ] (k1 : K1) {ζ : (Γ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (z : IsSemisimplePoint ζ) {η : Γ →* ℤ_[p]ˣ} (c : Continuous η) (h : ζ (ch η) = 1)
include k1 z c h
end ProPGrothendieck.IR.J2
