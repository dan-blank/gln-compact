import GaussianModel.FormsAsCovers.NearClass.Archimedean.NormBound
import GaussianModel.FormsAsCovers.SheafTests.Main

namespace FormsAsCovers.Infinity.True.Single

open Tests Filter Topology Near.Arch
open MvPolynomial (X)

noncomputable section

variable {P : Type} {Y : Space P}

structure Data (Y : Space P) where
  (z υ : P → ℝ)
  (V E τ : P → ℝ)
  Z : P → ℝ
  Det : P → ℂ → ℝ → Prop
  Strip : ℂ → (P → ℝ) → Prop
  ζ : ℕ → Tests.Poly P
  theories : Filter (Sheaves P × ℝ)

namespace Data

variable (d : Data Y)

def D : P → ℝ := (d.υ ⊓ d.E) ⊔ 0

end Data

end

end FormsAsCovers.Infinity.True.Single
