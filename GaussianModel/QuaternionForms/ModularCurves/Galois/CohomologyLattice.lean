import GaussianModel.QuaternionForms.ModularCurves.Kummer.EichlerShimuraCongruence
import GaussianModel.QuaternionForms.ModularCurves.Kummer.Eisenstein

noncomputable section
namespace QuaternionForms.Modular
open CongruenceSubgroup Finset

structure Frame (N r : ℕ) where
  loop : Fin r → Gamma0 N
  coord : Gamma0 N → Fin r → ℤ
  coord_mul (γ δ) : coord (γ * δ) = coord γ + coord δ
  coord_shift : coord (shift N) = 0
  coord_loop (i) : coord (loop i) = Pi.single i 1
  spans : ∃ M ≠ 0, ∀ (A : Type) [CommGroup A] (φ : Gamma0 N →* A), φ (shift N) = 1 → ∀ γ, φ γ ^ (M : ℕ) = (∏ i, φ (loop i) ^ coord γ i) ^ M

variable {N r m : ℕ}

namespace Frame
variable (B : Frame N r) {z : Fin r → ℂ}

theorem coord_upper {γ : Gamma0 N} (h : γ.1 1 0 = 0) : B.coord γ = 0 := by
  have : γ * γ = shift N ^ (2 * γ.1 0 0 * γ.1 0 1) := Subtype.ext <| Subtype.ext <| by
    have d := (Matrix.det_fin_two _).symm.trans γ.1.2
    rw [h, mul_zero, sub_zero, Int.mul_eq_one_iff_eq_one_or_neg_one] at d
    refine Eq.trans (?_ : γ.1.1 * γ.1.1 = _) (ModularGroup.coe_T_zpow _).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h] <;> grind
  obtain ⟨φ, e⟩ : ∃ φ : Gamma0 N →* Multiplicative (Fin r → ℤ), ∀ γ, (φ γ).toAdd = B.coord γ := ⟨.mk' (fun γ => .ofAdd (B.coord γ)) B.coord_mul, fun _ => rfl⟩
  ext i; simpa [e, B.coord_shift] using congrArg (fun γ => (φ γ).toAdd i) this

def torus (z : Fin r → ℂ) (γ : Gamma0 N) : ℂ := ∏ i, z i ^ B.coord γ i

@[simp] theorem torus_loop (i) : B.torus z (B.loop i) = z i := by simp [torus, B.coord_loop, Pi.single_apply]

theorem torus_pow (m : ℕ) : B.torus z ^ m = B.torus (z ^ m) := funext fun γ => by
  simp only [Pi.pow_apply, torus, ← prod_pow]; simp only [← zpow_natCast, ← zpow_mul, mul_comm]

theorem torus_order (h : z ^ m = 1) : B.torus z ^ m = 1 := by rw [torus_pow, h]; ext; simp [torus]

variable [NeZero N]

theorem exists_has (hm : m ≠ 0) (h : z ^ m = 1) : ∃ w, Has (B.torus z) w :=
  have up (γ : Gamma0 N) (h : γ.1 1 0 = 0) : B.torus z γ = 1 := by simp [torus, B.coord_upper h]
  have n (i) : z i ≠ 0 := ne_zero_pow hm ((congrFun h i).trans_ne one_ne_zero)
  Modular.exists_has ⟨⟨B.torus z, up 1 rfl⟩, fun _ _ => by simp [torus, B.coord_mul, zpow_add₀ (n _), prod_mul_distrib]⟩ hm (congrFun (B.torus_order h)) up

end Frame
end QuaternionForms.Modular
