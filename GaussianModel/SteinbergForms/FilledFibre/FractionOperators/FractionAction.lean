import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.BlockLinearAlgebra

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b p q U : Bop K} {θ ε δ η : ℝ} {S Z : Set Site} {X α : Type} [Fintype α] {k : ℕ}
  {π : α → Bop K}

structure IsRel (S : Set Site) (R : ℝ → Bop K → Bop K → Prop) : Prop where
  zero (t) : R t 0 0
  add {t u v u' v'} : R t u v → R t u' v' → R t (u + u') (v + v')
  right {r s t u v c} : R t u v → Deep s c → r ≤ t + s → R r (u * c) (v * c)
  left {r s t u v c} : R t u v → Deep s c → c.On Sᶜ → r ≤ t + s → R r (c * u) (c * v)

structure Fills (Z : Set Site) (π : α → Bop K) (δ ε : ℝ) (p : Bop K) : Prop where
  off : p.On Zᶜ
  sum_mul : (∑ j, π j) * p = p
  count : (∑ j, π j).rank - p.count δ ≤ ε

end SteinbergForms.Filling.Stage
