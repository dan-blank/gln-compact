import Functoriality.Statements.CentreFiniteness.AnalyticDefs
import Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
abbrev MatrixTupleIndex (T : Type) (n : ℕ) := T × Fin n × Fin n
variable {T : Type} {n : ℕ}
def evalMatrixTuple (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (ξ : T → Matrix (Fin n) (Fin n) ℂ) : ℂ := eval (fun i => ξ i.1 i.2.1 i.2.2) p
def InvAt (p : MvPolynomial (MatrixTupleIndex T n) ℂ) (g : T → GL (Fin n) ℂ) : Prop :=
  ∀ ξ : T → Matrix (Fin n) (Fin n) ℂ, evalMatrixTuple p (fun τ => (g τ).val * ξ τ * (g τ)⁻¹.val) = evalMatrixTuple p ξ
def RealFormZariskiDense : Prop := ∀ (ι : Type) [Fintype ι] (R : Submodule ℝ (ι → ℂ)), Submodule.span ℂ (R : Set (ι → ℂ)) = ⊤ →
  ∀ p : MvPolynomial ι ℂ, (∀ x ∈ R, eval x p = 0) → p = 0
def Z2c : Prop := ∀ (T : Type) [Fintype T] (n : ℕ) (A : Type) [CommRing A] [Algebra ℝ A] (χ : T → A →ₐ[ℝ] ℂ), Split χ →
  ∀ d (p : MvPolynomial (MatrixTupleIndex T n) ℂ), p.IsHomogeneous d →
    (∀ h : GL (Fin n) A, InvAt p fun τ => GeneralLinearGroup.map (χ τ : A →+* ℂ) h) → ∀ g, InvAt p g
def Z2 : Prop := RealFormZariskiDense → Z2c
end AutomorphicRepComparison.Z
