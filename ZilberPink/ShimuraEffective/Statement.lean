import ZilberPink.Shimura.Statement

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open ShimuraZilberPink MvPolynomial

variable {n : ℕ} (L : LieLat n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

variable {r : ℕ} (θ : Fin r → Fr L J₀ → ℂ)

end ShimuraEffective
