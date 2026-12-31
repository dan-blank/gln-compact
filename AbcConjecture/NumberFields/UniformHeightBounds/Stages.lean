import AbcConjecture.NumberFields.UniformHeightBounds.Main

noncomputable section
namespace AbcNumberFields.Family
open NumberField Height MvPolynomial Module GaussHyp

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

structure State (β : τ → Bool) (x : τ → F) (n : ℕ) where
  D : Finset τ
  R : τ → MvPolynomial τ ℤ
  small : ∀ l ∈ D, Small β n (R l)
  zero : ∀ l ∈ D, aeval x (R l) = 0
  jacobian : (Matrix.of fun i j : D => aeval x (pderiv j.1 (R i.1))).det ≠ 0
  base : ∀ l ∈ D, β l = true → ∀ l' ∈ (R l).vars, β l' = true

end State

end AbcNumberFields.Family
