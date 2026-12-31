import ZilberPink.Shimura.Reduction

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.Lie
open Matrix Complex
variable {n : ℕ} (L : LieLat n)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive Orb (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : Orb ϖ 0
  | s (m : ι → ℤ) (i : ι) : Orb ϖ m → Orb ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def Two (ϖ μ : ι → ℤ) : Prop := ∀ m m', Orb A ϖ m → Orb A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
end
variable {L}
variable (L)
end ShimuraZilberPink.Lie
