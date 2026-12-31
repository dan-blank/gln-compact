import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes

noncomputable section

namespace SteinbergRankThree.Lam.Exchange
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝕜 : Coef} {a b : Bool} {y : Hs} {t : ℝ}
  {m : Bool → GL (Fin 3) ℚ_[ℓ]} {θ θ' : σ → (Bool → Hs) → Cl}

variable (m) in
def swap (z : Bool → Hs) (a : Bool) : Hs := (m a * (m !a)⁻¹) • z !a

@[simp] theorem swap_swap (z) : swap m (swap m z) = z := by funext a; simp [swap, mul_smul]

variable {L : Cuts K (Bool → Hs) (Bool → G)} {s s' : L.Fun}

local notation "T[" a ", " y ", " t "]" => L.along a (fun _ => y) t
local notation "W" => L.app fun _ f z => f (swap m z)

end SteinbergRankThree.Lam.Exchange
