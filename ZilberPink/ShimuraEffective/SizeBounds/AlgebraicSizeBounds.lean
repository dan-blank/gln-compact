import ZilberPink.ShimuraEffective.SizeBounds.Defs
import ZilberPink.ShimuraEffective.SizeBounds.SmallAlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.SizeClosure
open MvPolynomial

section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem algebraicSize_mono (h : IsSmallAlgebraicNumber R x) (l : R ≤ R') : IsSmallAlgebraicNumber R' x := SmallElementCondition.mono h l
theorem algebraicSize_zero (p : 1 ≤ R) : IsSmallAlgebraicNumber R (0 : K) := smallAlgebraic_zero p
theorem algebraicSize_add (h : IsSmallAlgebraicNumber R x) (h' : IsSmallAlgebraicNumber R y) (l : 2 ≤ R) : IsSmallAlgebraicNumber (pw^[4] R) (x + y) := SmallElementCondition.add h h' l
theorem algebraicSize_mul (h : IsSmallAlgebraicNumber R x) (h' : IsSmallAlgebraicNumber R y) (l : 2 ≤ R) : IsSmallAlgebraicNumber (pw^[4] R) (x * y) := SmallElementCondition.mul h h' l
theorem ps_mono (h : IsSmallPolynomial R P) (l : R ≤ R') : IsSmallPolynomial R' P := SmallMvPolynomialCondition.mono h l
theorem ps_C (h : IsSmallAlgebraicNumber R x) : IsSmallPolynomial R (C x : MvPolynomial σ K) := smallPolynomial_C h
theorem ps_sum {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsSmallPolynomial R (f a)) : IsSmallPolynomial (pw^[4] R) (∑ a ∈ s, f a) := smallPolynomial_sum c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem ps_prod {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, IsSmallPolynomial R (f a)) : IsSmallPolynomial (pw^[8] R) (∏ a ∈ s, f a) :=
  smallPolynomial_prod n c h
theorem ps_mul (h : IsSmallPolynomial R P) (h' : IsSmallPolynomial R Q) (l : 2 ≤ R) : IsSmallPolynomial (pw^[8] R) (P * Q) := SmallMvPolynomialCondition.mul n h h' l
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
end ShimuraEffective.SizeClosure
