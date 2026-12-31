import GaussianModel.SteinbergRankThree.Frobenius.LimitOverPrimes
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Unif Matrix
open scoped ComplexConjugate
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes}
  {f : SteinbergForm} (A : Algebraic 𝒞 f) {l : Filter (Prime W)} {x : Prime W} {u : Fin A.d → ℂ} {ζ : ℂ}

def symm (α : Fin 3 → ℂ) : Fin 4 → ℂ := ![1, α 0 + α 1 + α 2, α 0 * α 1 + α 0 * α 2 + α 1 * α 2, α 0 * α 1 * α 2]

end
end SteinbergRankThree.Frobenius
