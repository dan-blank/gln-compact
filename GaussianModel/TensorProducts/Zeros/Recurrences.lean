import Mathlib

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Asymptotics Real Polynomial

variable {f e w : ℝ → ℂ} {ℓ ℓ' : ℝ} {μ : ℂ} {P P' : ℂ[X]} {V W : Submodule ℂ (ℝ → ℂ)}

def shift (ℓ : ℝ) : Module.End ℂ (ℝ → ℂ) := LinearMap.funLeft ℂ ℂ (· + ℓ)

@[simp] theorem shift_apply (t) : shift ℓ f t = f (t + ℓ) := rfl

def exponentialCharacter₂ (τ t : ℝ) : ℂ := Complex.exp ((τ * t : ℝ) * .I)

@[simp] theorem norm_tone_eq_one (τ t) : ‖exponentialCharacter₂ τ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem tone_zero_right (τ) : exponentialCharacter₂ τ 0 = 1 := by simp [exponentialCharacter₂]
@[simp] theorem tone_zero_left (t) : exponentialCharacter₂ 0 t = 1 := by simp [exponentialCharacter₂]
theorem tone_add_left (τ σ t) : exponentialCharacter₂ (τ + σ) t = exponentialCharacter₂ τ t * exponentialCharacter₂ σ t := by simp [exponentialCharacter₂, add_mul, Complex.exp_add]
@[simp] theorem tone_mul_tone_neg (τ t) : exponentialCharacter₂ τ t * exponentialCharacter₂ (-τ) t = 1 := by simp [← tone_add_left]
@[fun_prop] theorem continuous_uncurry_tone : Continuous fun x : ℝ × ℝ => exponentialCharacter₂ x.1 x.2 := by unfold exponentialCharacter₂; fun_prop

end GaussianTensorProducts.Zeros
