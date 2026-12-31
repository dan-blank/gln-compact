import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Limits.MatrixPointLimits
import GaussianModel.RankTwo.Foundations.ValuedLimits.Submodules

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Equiv

variable {F E : Lin} [Tensor F] [Tensor E] {k : SubField F} {e : Maass.PPoint k E} {R S : Set Site} {N A : F.Sub Unit} {r s η : ℝ}

variable [ValuedField E] {M : E.Mod Unit}

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (V : ValuedPow 𝒰 1 E) (c : R.Countable) (x : I → MatrixValuedPoint e R)

abbrev power : MatrixValuedPoint (e.push (V.diag one_pos)) R := lim c V x _ fun _ => rfl

end SteinbergRankThree.Gauss.MatrixValuedPoint
