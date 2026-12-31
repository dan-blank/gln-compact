import GaussianModel.MaassForms.TwoLegs.Reciprocity.Sign.ZerosDetermineFactors

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Sign
open GaussianFoundations Complex Filter Set GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun GaussianFoundations.Statement
open GaussianFoundations.Motives.Conductors (Completes logLocalFactorProduct)
variable {a b b₀ b₁ : ℝ → ℂ} {s x y : ℂ} {r r' r₀ r₁ p : ℕ} {f g Λ Λ' Λ₀ Λ₁ : ℂ → ℂ}

theorem factorAt_sum {n : ℕ} (x : Fin n → ℂ) (u : ∀ i, ‖x i‖ = 1) (hp : p.Prime) (l : 0 < s.re) (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = ∑ i, x i ^ j) :
    factorAt a p s = (∏ i, (1 - x i * p ^ (-s)))⁻¹ := by
  rw [factorAt_unitary (U := Matrix.diagonal x) (Matrix.mem_unitaryGroup_iff.2 (by simp [Matrix.star_eq_conjTranspose, mul_conj', u])) hp
    (by simpa [Matrix.diagonal_pow]) l, ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  simp [mul_comm]

end Maass.Legs.ReciprocityClassField.Sign
