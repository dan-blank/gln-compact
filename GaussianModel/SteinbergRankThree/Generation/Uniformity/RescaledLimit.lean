import GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import GaussianModel.SteinbergRankThree.Generation.Defs

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology SteinbergRankThree.Frame CoordinateGeneration

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P I ι : Type} [MulAction G P] [Finite ι] {S : Surface Ω G P}
  (v : S.Var) (𝒰 : Ultrafilter I) (t : I → ℝ)

structure Limit where
  surface : Surface (FieldUltrapower 𝒰 Ω) G (I → P)
  var : surface.Var
  pos (i) : 0 < t i
  bound : surface.bound = S.bound
  nhd : surface.nhd = S.nhd
  const : var.const = v.const.upow 𝒰
  pt : var.pt = fun _ => v.pt
  frames {U} : U ∈ var.frames ↔ ∃ T, (∀ i, T i ∈ v.frames) ∧ IsLim t T U

variable [Countable I] {t}

end SteinbergRankThree.Surface.Var
