import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Pairings
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Cochains
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.ContinuousAction
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.ConstantExtension
import GaussianModel.RankTwo.BaseChange.Values.Presentation
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.FiniteLevels
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.NefCriterion

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Finsupp

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {f : SteinbergForm}

def space : Submodule ℝ (Prim 𝓜.classes.H) := (𝓜.base.trueClasses.comap (Prim.val (h := 𝓜.classes.H)).toLinearMap).topologicalClosure

instance : CompleteSpace (space 𝓜) := Submodule.topologicalClosure.completeSpace _

end SteinbergRankThree.Descent.Representation
