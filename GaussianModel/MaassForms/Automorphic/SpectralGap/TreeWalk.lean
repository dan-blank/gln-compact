import GaussianModel.MaassForms.Adelic.HaarMeasure
import GaussianModel.MaassForms.Automorphic.SpectralGap.MeanValue

noncomputable section
namespace Maass.Automorphic.Gap
open Adelic
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {f : Edges ℓ → ℝ} {C : ℝ}

variable (ℓ) in
def triangular (n t : ℤ) : SL(2, ℚ) := ⟨!![ℓ ^ n, t / ℓ; 0, ((ℓ : ℚ) ^ n)⁻¹], by simp [zpow_ne_zero, NeZero.ne]⟩

@[simp] theorem coe_triangular (n t) : (triangular ℓ n t).1 = !![(ℓ : ℚ) ^ n, t / ℓ; 0, ((ℓ : ℚ) ^ n)⁻¹] := rfl

def depth : Bool → Option (Fin ℓ) → ℤ
  | true, i => if i = none then -1 else 0
  | false, i => if i = some 0 then 0 else 1

variable (ℓ) in
def rate (odd : Bool) : ℝ := (ℓ + 1 : ℝ)⁻¹ * ∑ i : Option (Fin ℓ), ((ℓ : ℝ) ^ (-1 / 20 : ℝ)) ^ depth odd i

end Maass.Automorphic.Gap
