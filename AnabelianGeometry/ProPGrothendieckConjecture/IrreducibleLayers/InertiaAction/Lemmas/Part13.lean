import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Tripod

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative Filter Topology
open AbsoluteGrothendieck.SecondMomentDistributions (IsHom)
variable {p : ℕ} [hp : Fact p.Prime]
variable (Y : InertiaTripod p)
def ZlD (D : Module.End ℂ_[p] (Y.T → ℂ_[p])) : Prop := ∀ (N : OpenNormalSubgroup Y.T) f, (∀ n ∈ N, ∀ y, f (n * y) = f y) → Zn N (D f) ∧ (∀ (i : Fin 2) y, D f (y * Y.x i.castSucc) = D f y + ![f, 0] i y) ∧
  ∀ A : AddSubgroup ℂ_[p], IsClosed (A : Set ℂ_[p]) → (∀ y, f y ∈ A) → ∀ y, D f y ∈ A
variable {Y} {D : Module.End ℂ_[p] (Y.T → ℂ_[p])} (hD : ZlD Y D)
include hD
omit hD
end ProPGrothendieck.IR.J2
