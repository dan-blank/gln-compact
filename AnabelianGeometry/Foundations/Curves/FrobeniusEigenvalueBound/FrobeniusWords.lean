import Mathlib
/-! Words in a field automorphism: an integral polynomial acting on the multiplicative group. -/
noncomputable section
open Polynomial
namespace PadicSections.G.FrobeniusEigenvalueBound
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

/-- The polynomial `R` in `φ`, applied to `x` in multiplicative notation. -/
def word (φ : Ω ≃ₐ[K] Ω) (R : ℤ[X]) (x : Ω) : Ω := ∏ i ∈ Finset.range (R.natDegree + 1), (φ ^ i) x ^ R.coeff i

/-- `φ` as an endomorphism of the group of units. -/
def unitsEnd (φ : Ω ≃ₐ[K] Ω) : Module.End ℤ (Additive Ωˣ) := (MonoidHom.toAdditive (Units.map (φ : Ω →* Ω))).toIntLinearMap

theorem unitsEnd_pow (φ : Ω ≃ₐ[K] Ω) (i : ℕ) (u : Additive Ωˣ) : (((unitsEnd φ ^ i) u).toMul : Ω) = (φ ^ i) u.toMul := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]; rfl

theorem word_eq_aeval (φ : Ω ≃ₐ[K] Ω) (R : ℤ[X]) (u : Ωˣ) : word φ R u = ((aeval (unitsEnd φ) R (Additive.ofMul u)).toMul : Ω) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, toMul_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, toMul_zsmul, Units.val_zpow_eq_zpow_val, unitsEnd_pow]; rfl

/-- The product of polynomials acts as the composite. -/
theorem word_mul (φ : Ω ≃ₐ[K] Ω) (P Q : ℤ[X]) {x : Ω} (x0 : x ≠ 0) : word φ (P * Q) x = word φ P (word φ Q x) := by
  obtain ⟨u, rfl⟩ : ∃ u : Ωˣ, (u : Ω) = x := ⟨Units.mk0 x x0, rfl⟩
  rw [word_eq_aeval φ Q, word_eq_aeval, word_eq_aeval, map_mul, Module.End.mul_apply]; rfl

theorem word_X_pow_sub_one (φ : Ω ≃ₐ[K] Ω) (m : ℕ) {x : Ω} (x0 : x ≠ 0) : word φ (X ^ m - 1) x = (φ ^ m) x / x := by
  obtain ⟨u, rfl⟩ : ∃ u : Ωˣ, (u : Ω) = x := ⟨Units.mk0 x x0, rfl⟩
  rw [word_eq_aeval, map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, toMul_sub, Units.val_div_eq_div_val, unitsEnd_pow]; rfl

theorem word_pow (φ : Ω ≃ₐ[K] Ω) (R : ℤ[X]) (x : Ω) (n : ℕ) : word φ R (x ^ n) = word φ R x ^ n := by
  simp only [word, ← Finset.prod_pow, map_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast _ n, ← zpow_natCast _ n, ← zpow_mul, ← zpow_mul, mul_comm]

/-- An isomorphism of fields carries words to words. -/
theorem map_word {Ω' : Type} [Field Ω'] [Algebra K Ω'] (e : Ω ≃ₐ[K] Ω') (φ : Ω ≃ₐ[K] Ω) (R : ℤ[X]) (x : Ω) :
    e (word φ R x) = word (e.symm.trans (φ.trans e)) R (e x) := by
  have h : ∀ i y, ((e.symm.trans (φ.trans e)) ^ i) (e y) = e ((φ ^ i) y) := fun i => by
    induction i with
    | zero => intro y; rfl
    | succ i ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, pow_succ, AlgEquiv.mul_apply, ← ih]; simp
  rw [word, word, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, h]
end PadicSections.G.FrobeniusEigenvalueBound
