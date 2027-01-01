import GaussianModel.MaassForms.Adelic.Matrix
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.MaassForms.Variety.Defs
import GaussianModel.MaassForms.RichFields.LimitsOfTypes
import GaussianModel.RankTwo.Planes.Defs
import GaussianModel.RankTwo.Planes.Polynomials.Defs

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {ι α : Type} [Finite ι]

section
variable {L : Lin} [World L] {W : AllFields τ L} 

variable (W)

def meet (z : Qbar) (ζ : ℕ) : L.Div := -W.size (ζ - z) ⊔ 0

def Regular (A : Qbar → L.Sub ι) (ε δ : ℝ) (z : Qbar) : Prop := ∀ᶠ ζ : ℕ in atTop, distAt ((2 * ε) • meet W z ζ) (A z) (A ζ) ≤ δ

end

variable {Q : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L) (κ : Type) [Finite κ]

structure Jets (S : Finset α) (c : α → Qbar) (ε : α → ℝ) (e : ℝ) : Prop where
  inj : Set.InjOn c S
  pos : 0 < e
  nonneg : ∀ j ∈ S, 0 ≤ ε j
  le : ∀ j ∈ S, ε j ≤ e

end RankTwoForms.Points.Line
