import GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.GenericReduction
import GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.SimultaneousTranslates
import GaussianModel.SteinbergRankThree.Separation.Contacts.ReductionToExactPairs

noncomputable section
namespace SteinbergRankThree.Separation.Orbit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface.Var Surface.Ground.Tiny
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {V : Set 𝔾} {b : ℝ}

variable {𝓜}

variable {I : Type} (𝒰 : Ultrafilter I) (P : I → Val K) {y y' : I → CMPoint}

instance (p : 𝓜.v.Tiny V b) : HasLim fun i => kernel p (y i) :=
  .of_on p.T.countable fun _ => (down 𝓜).toPPoint.on (𝓜.rational _ _ p.mem _) (p.T.on_K ..)

def limit (y : I → CMPoint) (p : 𝓜.v.Tiny V b) := ulim 𝒰 fun i => (P i).toPoint (kernel p (y i))

variable {𝒰 P}

variable (s : Tendsto P 𝒰 (sound K))
include s

attribute [irreducible] limit

end SteinbergRankThree.Separation.Orbit
