import GaussianModel.SteinbergRankThree.Generation.GridTests.ModuleSemiring
import GaussianModel.SteinbergRankThree.Generation.GridTests.Lagrange
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.NormDistance
import GaussianModel.SteinbergRankThree.Generation.PeakSections.Main

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef} {X G P : Type} [Leaf P] {R L j : ℕ} {ρ σ : X → ℝ≥0} {Y : Set X} {M : Submodule 𝕜.int (X → Cl)}

theorem Bd_mul : Bd 𝕜 Y ρ * Bd 𝕜 Y σ ≤ Bd 𝕜 Y (ρ * σ) :=
  mul_le.2 fun f h g k a m => (nnnorm_mul (f a) (g a)).trans_le (mul_le_mul' (h a m) (k a m))

theorem mul_Bd (h : M ≤ Bd 𝕜 Y 1) : M * Bd 𝕜 Y ρ ≤ Bd 𝕜 Y ρ := by grw [h, Bd_mul, one_mul]

theorem pull_le_Bd (x : X → P) {W τ} (h : ∀ a ∈ Y, x a ∈ W) : pull x (Sec 𝕜 W τ) ≤ Bd 𝕜 Y fun a => τ (x a) := by
  rintro _ ⟨f, k, rfl⟩ a m; exact k.2 _ (h a m)

variable (𝕜) in
def modulus {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R) (ρ : X → ℝ≥0) : Modulus (Submodule 𝕜.int (X → Cl)) where
  A := pull x (Sec 𝕜 (region Hs R) 1)
  Z := Bd 𝕜 .univ ρ
  one_le := one_le.2 ⟨1, (Integral 𝕜 _).one_mem, rfl⟩
  mul_le := (map_mul (pull x) ..).ge.trans (pull_mono x (Integral 𝕜 _).isIdempotentElem_toSubmodule.le)
  null := mul_Bd (pull_le_Bd x fun a _ => hx a)

end SteinbergRankThree.CoordinateGeneration.Patch
