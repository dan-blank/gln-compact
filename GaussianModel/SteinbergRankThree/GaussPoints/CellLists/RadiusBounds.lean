import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Main
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre Hodge Hodge.Variety Gauss.Lists
open Frobenius (push)
open scoped ENNReal NNReal

@[simps] def Shape.map {F F' : Lin} [Tensor F] [Tensor F'] (e : SitedFieldEmbedding F F') (σ : Shape F) : Shape F' := ⟨e σ.A, e σ.C, σ.a, σ.r⟩

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {δ ε : ℝ}

variable [𝓜.v.Pointed]

variable {s : 𝓜.v.Stage} {ψ : Profile 𝔾} {Λ : Cell 𝓜.Fn} {A : 𝓜.Fn.Sub Unit} {η t : ℝ}

end SteinbergRankThree.Gauss
