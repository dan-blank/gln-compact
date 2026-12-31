import GaussianModel.SteinbergRankThree.Line.Frames.StandardFrames
import GaussianModel.MaassForms.Line.Frames.Semicontinuity

noncomputable section
set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Line
open Maass GaussianFoundations Adic Filter Topology Polynomial Matrix Module Fractions IsUltrametricDist
open scoped Kronecker
open GaussianFoundations.Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] {v : Place K} {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Embedding v E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

def second (u : Away v) : Filter (Away v) := map₂ (fun v' a => u + v' + addr v a) (𝓝 0) (⨅ r, 𝓟 (disc v r : Set _))

namespace Fractions
export Maass.Line.Fractions (Shrinks exists_depth)
end Fractions

end SteinbergRankThree.Line
