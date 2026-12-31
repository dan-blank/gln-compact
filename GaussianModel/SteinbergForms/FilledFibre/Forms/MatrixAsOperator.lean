import GaussianModel.SteinbergForms.FilledFibre.Forms.Operators
import GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import GaussianModel.RankTwo.Foundations.TensorProducts.Length
import GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open Maass.Reduction.ValuationRanks.Valuations (diag_apply)
open SteinbergRankThree.Bop (toMap)

section
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

def Off.subring {P : Type} (S : Set Site) : Subring (P → Bop K) where
  carrier := {a | Off S a}
  zero_mem' := .zero
  one_mem' := .one
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' := .mul

def Forms.ringOff (Y : Forms n K) (S : Set Site) : Subring (Y.Pt → Bop K) := Y.ring ⊓ Off.subring S
end

namespace FilledFibreForms
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {ι κ μ m : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Finite m] {S : Set Site} {t : ℝ}

variable (K ι) in
structure Packing (S : Set Site) where
  (u w : ι → Bop K)
  q : Bop K
  norm_u (i) : ‖u i‖ ≤ 1
  norm_w (i) : ‖w i‖ ≤ 1
  on_u (i) : (u i).On Sᶜ
  on_w (i) : (w i).On Sᶜ
  w_u (i) : w i * u i = q
  w_u_ne {i j} : i ≠ j → w i * u j = 0
  sum : ∑ i, u i * w i = 1
  rank_q : Nat.card ι * q.rank = 1

variable {V : K.Sub m}
end FilledFibreForms

end SteinbergForms.Filling
