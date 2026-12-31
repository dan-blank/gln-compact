import Mathlib

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Asymptotics Real Polynomial

variable {f e w : ℝ → ℂ} {ℓ ℓ' : ℝ} {μ : ℂ} {P P' : ℂ[X]} {V W : Submodule ℂ (ℝ → ℂ)}

def shift (ℓ : ℝ) : Module.End ℂ (ℝ → ℂ) := LinearMap.funLeft ℂ ℂ (· + ℓ)

@[simp] theorem shift_apply (t) : shift ℓ f t = f (t + ℓ) := rfl

theorem shift_pow (k : ℕ) : shift ℓ ^ k = shift (k * ℓ) := by
  induction k with
  | zero => ext; simp
  | succ k h => ext; simp [pow_succ, h, add_mul, add_assoc]

def exponentialCharacter₂ (τ t : ℝ) : ℂ := Complex.exp ((τ * t : ℝ) * .I)

@[simp] theorem norm_tone_eq_one (τ t) : ‖exponentialCharacter₂ τ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem tone_zero_right (τ) : exponentialCharacter₂ τ 0 = 1 := by simp [exponentialCharacter₂]
@[simp] theorem tone_zero_left (t) : exponentialCharacter₂ 0 t = 1 := by simp [exponentialCharacter₂]
theorem tone_add_right (τ t u) : exponentialCharacter₂ τ (t + u) = exponentialCharacter₂ τ t * exponentialCharacter₂ τ u := by simp [exponentialCharacter₂, mul_add, add_mul, Complex.exp_add]
theorem tone_add_left (τ σ t) : exponentialCharacter₂ (τ + σ) t = exponentialCharacter₂ τ t * exponentialCharacter₂ σ t := by simp [exponentialCharacter₂, add_mul, Complex.exp_add]
@[simp] theorem tone_mul_tone_neg (τ t) : exponentialCharacter₂ τ t * exponentialCharacter₂ (-τ) t = 1 := by simp [← tone_add_left]
@[fun_prop] theorem continuous_uncurry_tone : Continuous fun x : ℝ × ℝ => exponentialCharacter₂ x.1 x.2 := by unfold exponentialCharacter₂; fun_prop

def small : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 2), f =O[atTop] fun t => exp (-κ * t)}
  zero_mem' _ _ := isBigO_zero ..
  add_mem' a b κ k := (a κ k).add (b κ k)
  smul_mem' c _ a κ k := (a κ k).const_smul_left c

def trigonometricPolynomials₃ : Submodule ℂ (ℝ → ℂ) := .span ℂ (.range exponentialCharacter₂)

def slow : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | f =O[atTop] (fun _ => (1 : ℝ)) ∧ Tendsto (fun x : ℝ × ℝ => f (x.2 + x.1) - f x.2) (𝓝 0 ×ˢ atTop) (𝓝 0)}
  zero_mem' := ⟨isBigO_zero .., by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by simpa [add_sub_add_comm] using a.2.add b.2⟩
  smul_mem' c _ a := ⟨a.1.const_smul_left c, by simpa [mul_sub] using a.2.const_mul c⟩

def Invariant (V : Submodule ℂ (ℝ → ℂ)) : Prop := ∀ ℓ ⦃f⦄, f ∈ V → shift ℓ f ∈ V

theorem Invariant.aeval_smul (i : Invariant V) (h : f ∈ V) (c : ℂ) (ℓ) (P : ℂ[X]) : aeval (c • shift ℓ) P f ∈ V := by
  simp only [aeval_eq_sum_range, _root_.smul_pow, shift_pow, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun _ _ => V.smul_mem _ (V.smul_mem _ (i _ h))

theorem Invariant.aeval (i : Invariant V) (h : f ∈ V) (ℓ) (P : ℂ[X]) : aeval (shift ℓ) P f ∈ V := by simpa using i.aeval_smul h 1 ℓ P

theorem tone_mem_trig (τ) : exponentialCharacter₂ τ ∈ trigonometricPolynomials₃ := Submodule.subset_span ⟨τ, rfl⟩

def op (ℓ : ℝ) (P : ℂ[X]) : Module.End ℂ (ℝ → ℂ) := aeval ((exp (ℓ / 2) : ℂ) • shift ℓ) P

def IsRecurrence (ℓ : ℝ) (P : ℂ[X]) : Prop := ∀ z, P.eval z = 0 → ‖z‖ = exp (ℓ / 2) ∨ ‖z‖ = exp (-ℓ / 2)

theorem IsRecurrence.neg (h : IsRecurrence ℓ P) : IsRecurrence (-ℓ) P := fun z e => by simpa using (h z e).symm

theorem IsRecurrence.ne_zero (h : IsRecurrence ℓ P) : P ≠ 0 := by rintro rfl; simpa [(exp_pos _).ne] using h 0 eval_zero

theorem IsRecurrence.cancel (r : IsRecurrence ℓ P) (i : Invariant V) (step : ∀ {μ f}, ‖μ‖ = 1 ∨ ‖μ‖ = exp (-ℓ) → f ∈ V → shift ℓ f - (μ : ℂ) • f ∈ W → f ∈ W)
    (m : f ∈ V) (h : op ℓ P f ∈ W) : f ∈ W := by
  induction IsAlgClosed.splits P using Submonoid.closure_induction generalizing f with
  | one => simpa [op] using h
  | mul P Q _ _ a b => exact b (fun z e => r z (by simp [e])) m (a (fun z e => r z (by simp [e])) (i.aeval_smul m ..) (by simpa only [op, map_mul, Module.End.mul_apply] using h))
  | mem P k =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := k
    · exact (W.smul_mem_iff (C_ne_zero.1 r.ne_zero)).1 (by simpa [op] using h)
    refine step (μ := -a / exp (ℓ / 2)) ?_ m ((W.smul_mem_iff (Complex.ofReal_ne_zero.2 (exp_ne_zero (ℓ / 2)))).1 ?_)
    · rw [norm_div, Complex.norm_real, norm_eq_abs, abs_exp]
      exact (r (-a) (by simp)).imp (fun e => by simp [e]) fun e => by rw [e, ← exp_sub]; ring_nf
    simpa [op, smul_sub, smul_smul, mul_div_cancel₀] using h

end GaussianTensorProducts.Zeros
