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

def torus (z : Fin r → ℂ) (γ : Gamma0 N) : ℂ := ∏ i, z i ^ B.coord γ i

@[simp] theorem torus_loop (i) : B.torus z (B.loop i) = z i := by simp [torus, B.coord_loop, Pi.single_apply]

variable [NeZero N]

end Frame
end QuaternionForms.Modular
