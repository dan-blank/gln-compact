import Functoriality.Statements.CentreFiniteness.Statement
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation
variable {T : Type}
def Split {A : Type} [CommRing A] [Algebra ℝ A] (χ : T → A →ₐ[ℝ] ℂ) : Prop :=
  Submodule.span ℂ (Set.range fun (x : A) (τ : T) => χ τ x) = ⊤ ∧ ∀ x, (∀ τ, χ τ x ≠ 0) → IsUnit x
section an
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
variable {F n} in
theorem smoothAtInfinity_mul {φ ψ : AdelicFunction F n} (a : IsSmoothAtInfinity φ) (b : IsSmoothAtInfinity ψ) : IsSmoothAtInfinity (φ * ψ) := by
  intro g
  obtain ⟨Φ, p, q⟩ := a g
  obtain ⟨Ψ, r, s⟩ := b g
  exact ⟨fun x => Φ x * Ψ x, ContDiffOn.mul p r, fun h => by simp only [Pi.mul_apply, q, s]⟩
variable {F n} in
theorem smoothAtInfinity_add {φ ψ : AdelicFunction F n} (a : IsSmoothAtInfinity φ) (b : IsSmoothAtInfinity ψ) : IsSmoothAtInfinity (φ + ψ) := by
  intro g
  obtain ⟨Φ, p, q⟩ := a g
  obtain ⟨Ψ, r, s⟩ := b g
  exact ⟨fun x => Φ x + Ψ x, ContDiffOn.add p r, fun h => by simp only [Pi.add_apply, q, s]⟩
def SmoothFunctionAlgebra₂ : Subalgebra ℂ (AdelicFunction F n) where
  carrier := {φ | IsSmoothAtInfinity φ}
  mul_mem' := smoothAtInfinity_mul
  add_mem' := smoothAtInfinity_add
  algebraMap_mem' c := show IsSmoothAtInfinity (fun _ => c) from fun g => ⟨fun _ => c, contDiffOn_const, fun h => by simp only []⟩
abbrev InfiniteAdeleMatrix := Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)
abbrev SmoothFunctionEnd₂ := Module.End ℂ (SmoothFunctionAlgebra₂ F n)
end an
def AllF (P : ∀ (F : Type) [Field F] [NumberField F], ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), P F n
def LieDerivInCoordinates : Prop := AllF fun F _ _ n => IsOpen {x : Fin n → Fin n → InfiniteAdeleSpace F | IsUnit (Matrix.of x).det} ∧
  ∀ (f : AdelicFunction F n) (g : RamanujanSelberg.G F n) (Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ), ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} →
    (∀ h : GL (Fin n) (InfiniteAdeleSpace F), f (g * jArch h) = Φ h.val) → ∀ (Y : InfiniteAdeleMatrix F n) (h : GL (Fin n) (InfiniteAdeleSpace F)), D Y f (g * jArch h) = fderiv ℝ Φ h.val fun a b => (h.val * Y) a b
end AutomorphicRepComparison.Z
