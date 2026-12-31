import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
open NumberField Matrix
open scoped ContDiff Classical
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def D (X : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) (φ : AdelicFunction F n) (g : G F n) : ℂ :=
  deriv (fun t : ℝ => φ (g * jArch (Matrix.isUnit_exp (t • X)).unit)) 0
def IsSmoothAtInfinity (φ : AdelicFunction F n) : Prop := ∀ g, ∃ Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ,
  ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} ∧ ∀ h, φ (g * jArch h) = Φ h.val
end AutomorphicRepresentation
