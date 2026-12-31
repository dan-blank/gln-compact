import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem directSum_const_map_of_isUnit {t : Matrix ι ι K} (h : IsUnit t) (U : M.Sub Unit) :
    (HarderNarasimhan.directSumSub fun _ : ι => U).map t = HarderNarasimhan.directSumSub fun _ => U := by
  have e : (HarderNarasimhan.directSumSub fun _ : ι => U) = PP.Sub.pow ι U := PP.Sub.ext fun x => by rw [HarderNarasimhan.mem_directSumSub, PP.Sub.mem_pow]
  rw [e]
  exact PP.Sub.map_pow (mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h)) U
end Ba
end HeightLimitLattices
