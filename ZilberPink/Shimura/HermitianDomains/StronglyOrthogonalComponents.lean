import ZilberPink.Shimura.HermitianDomains.KillingForm
import ZilberPink.Shimura.HermitianDomains.FunctionalCalculus

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Finset
variable {n : ℕ} {L : LieLat n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (h : y ∈ pts L)
include h
omit h
variable (L) in
structure O0 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  adCommuteTheta : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ tht L y *ᵥ e j = 0)
  rest : ∀ i, ad L ℝ (y - ∑ j, (e j + tht L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ tht L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
end ShimuraZilberPink.L
