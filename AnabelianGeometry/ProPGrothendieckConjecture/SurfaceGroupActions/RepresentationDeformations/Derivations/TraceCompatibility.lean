import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.CommutatorSubmodule

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
def kbC (φ : n → X.Q → ℚ_[p]) : (n → ℂ_[p]) →ₗ[ℂ_[p]] X.F :=
  ⟨⟨cb φ, fun a b => funext fun q => by simp [cb, Finset.sum_add_distrib]⟩, fun a b => funext fun q => by simp [cb, Finset.mul_sum]⟩
def matrixBaseChangeAlgHom : Matrix n n ℚ_[p] →ₐ[ℚ_[p]] Matrix n n ℂ_[p] := (Algebra.ofId _ _).mapMatrix
end ProPGrothendieck.SurfaceGroupOuterActions.B
