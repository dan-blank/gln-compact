import GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open Maass.Reduction.ValuationRanks.Valuations (diag_apply diag_mem)
open SteinbergRankThree.Bop (toMap)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {S : Set Site}

namespace FilledFibreForms
namespace Packing
variable (P : Packing K ι S) {Z : K.Sub ι}

def map : K.Map Unit ι := toMap (.of fun i _ => P.w i)
@[simp] theorem map_apply (x) : P.map x = fun i => Bop.val (P.w i) x () := by ext; simp [map, Bop.toMap_apply]

end Packing
end FilledFibreForms
open FilledFibreForms

end SteinbergForms.Filling
