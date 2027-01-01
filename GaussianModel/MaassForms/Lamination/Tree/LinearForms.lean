import GaussianModel.MaassForms.Lamination.Tree.Basic
noncomputable section
namespace Maass.Lamination
open Adelic Set Filter Real Lamination.Tree IsUltrametricDist
variable {ℓ : ℕ} [Fact ℓ.Prime] {x z a b : ℂ_[ℓ]} {p q : Bool} {γ δ : RationalGLUnitDet ℓ}

def lin (p : Bool) (γ : RationalGLUnitDet ℓ) (a b : ℂ_[ℓ]) : ℝ :=
  max (‖a * (γ.1 0 0 : ℚ) + b * (γ.1 1 0 : ℚ)‖ * ℓ ^ p.toNat) ‖a * (γ.1 0 1 : ℚ) + b * (γ.1 1 1 : ℚ)‖

namespace Tree

variable (ℓ) in
def general (p : Bool) : Filter ℂ_[ℓ] := (⨅ x : ℂ_[ℓ], 𝓟 {z | ℓ ^ p.toNat ≤ ‖z - x‖}) ⊓ 𝓟 (above ℓ p)

instance : (general ℓ p).NeBot := ((hasBasis_iInf_principal_finite _).inf_principal _).neBot_iff.2 fun f =>
  (exists_above p f.toFinset).imp fun _ h => ⟨by simpa using h.2, h.1⟩

end Tree

end Maass.Lamination
