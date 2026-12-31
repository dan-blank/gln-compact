import GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles
import GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.DivisionInOneField
import GaussianModel.MaassForms.Variety.RiemannRoch.CutDegree
import GaussianModel.MaassForms.Variety.Order.Covering

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Filter Topology Real Growth
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {G : ℚ → ∀ n, Sys (Ω n)} {N A W D : ∀ n, (Ω n).Sub Unit} {U : I → Set Site} {ε : ℝ}

def system (W Y : ∀ n, (Ω n).Sub Unit) (n : I) : Sys (Ω n) := sys (W n) (Y n)

theorem rational_diagonal {Y : ℕ → ∀ n, Sys (Ω n)} {a : ι → ℝ} (y : ∀ᶠ j : ℕ in atTop, 𝓕.Rational (Y j) ∧ ∀ i, 𝓕.deg (Y j) i ≤ a i + 1 / (j + 1)) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Rational (fun n => Y (k n) n) ∧ ∀ i, 𝓕.deg (fun n => Y (k n) n) i ≤ a i := by
  have := rational_slow_diagonal (𝓕 := 𝓕) (X := Y) (u := fun _ _ => 1) (a := a)
  rw [show (𝓕.scale fun _ => 1) = 𝓕 from 𝓕.scale_one] at this
  refine this fun ε e => ?_
  filter_upwards [y, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const e] with j y l using ⟨y.1, fun i => by linarith [y.2 i]⟩

end
end Maass.Varieties.Printed.Sheaves
