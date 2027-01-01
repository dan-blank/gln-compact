import Mathlib
import GaussianModel.AllRanks.Statement

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Real

variable {q : ℕ} {a : ℕ → ℂ}

theorem Datum.Small.mono {D : Datum q} {M M' t y θ θ'} (h : D.Small a M t y θ θ') (l : M ≤ M') : D.Small a M' t y θ θ' :=
  h.imp fun _ h => ⟨fun m => (h.1 m).trans (mul_le_mul_of_nonneg_right l ArithmeticFunction.vonMangoldt_nonneg), h.2.1, h.2.2.trans l⟩

end GaussianTensorProducts.Zeros
