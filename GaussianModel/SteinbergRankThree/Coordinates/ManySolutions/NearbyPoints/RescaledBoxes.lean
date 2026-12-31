import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Near
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix
open MvPolynomial (monomial coeff_monomial_mul')

section
variable {ν : Type} [Fintype ν] {n q : ℕ}

@[simp] theorem boxExponent_apply₃ (e : ν → Fin n) (k) : expo e k = e k := rfl

end

variable [Datum] {σ : Scale} {α : Type} [Finite α] {ι κ : σ → Type} [∀ i, Fintype (ι i)]
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 𝕜' : Coef} (Y : α → K.Sub Unit) {b b' : Tests α κ ι (Pol Cl)} {T t q : ℕ} {M : ℝ}

end SteinbergRankThree.Coordinates.Many.Near
