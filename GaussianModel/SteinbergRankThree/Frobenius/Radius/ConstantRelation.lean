import GaussianModel.SteinbergRankThree.Frobenius.Radius.GeneratingSubspaces
import GaussianModel.SteinbergRankThree.Frobenius.Radius.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks
import GaussianModel.MaassForms.Variety.Hull.Basic

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss
open scoped NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (ζ : B.Pt) {N A C : F.Sub Unit} {M : B.κ.Sub Unit} {U U' : Sys F} {κ γ r : ℝ}

def Carries (c e : ℝ) (M : B.κ.Sub Unit) (A : F.Sub Unit) (U' : Sys F) : Prop := ∃ (N' A' : _) (R : B.κ.Sub (Unit ⊕ Unit)), sys N' A' = U' ∧
  R.map .snd ≤ B.c N' ∧ exc M (R.map .fst) ≤ c ∧ exc (ζ.j R) (ζ.x (A.prod (N' ⊓ A'))) ≤ exc (ζ.j R) (ζ.x ((N' ⊓ A').comap .snd)) + e

variable {ζ}

end SteinbergRankThree.Frobenius.Radius
