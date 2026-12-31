import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Polynomial
variable {𝕜 F : Type} [Field 𝕜] [CharZero 𝕜] [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F]
structure SymplecticSkewOperator (ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (N B : End 𝕜 F) (L : 𝕜) (k : ℕ) (R : Set F) : Prop where
  sk : ∀ x y, ω x y = -ω y x
  nd : ∀ x, (∀ y, ω x y = 0) → x = 0
  nN : ∀ x y, ω (N x) y = -ω x (N y)
  nB : ∀ x y, ω (B x) y + ω x (B y) = ((k : 𝕜) + 2) * L * ω x y
  L0 : L ≠ 0
  k0 : k ≠ 0
  h1 : N ^ (k + 1) = 0
  h2 : ∀ l, ∃ μ : ℕ, ((B - L • 1) ^ μ) ((N ^ k) l) = 0
  h3 : ∀ l, (∀ r ∈ R, ω ((N ^ k) l) r = 0) → (N ^ k) l = 0
  h4 : ∀ l, (N ^ k) l = 0 → ∃ l', N l = N (N l')
  h5 : ∀ x, N (B x) - B (N x) = L • N x
  h6 : ∀ l, N l = 0 → ∀ r ∈ R, ω (B l) r = L * ω l r
variable {ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {N B : End 𝕜 F} {L : 𝕜} {k : ℕ} {R : Set F} (D : SymplecticSkewOperator ω N B L k R)
include D
omit [CharZero 𝕜] [FiniteDimensional 𝕜 F]
end ProPGrothendieck.SO.A.B
