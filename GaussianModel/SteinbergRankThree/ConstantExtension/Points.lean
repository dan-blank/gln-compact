import GaussianModel.SteinbergRankThree.ConstantExtension.Points.RationalPoints

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology
open Maass.Legs (Restricts)

variable {L k k' K K' : Lin} [World L] [Integers.Large L] [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k']
  [Tensor K] [Complete K] [Tensor K'] [Complete K'] {Θ : Integers.Theta L} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ Z'} {ι I : Type} [Finite ι]

theorem exists_enlargement (N : Cover Θ Z) (e : PartialFieldEmb (constants L) k) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (𝓔 : Enlargement N k K), 𝓔.base = e := by
  obtain ⟨I, 𝒰, _, ξ, base⟩ := Points.exists_point N e
  exact ⟨_, _, inferInstance, (Points.stationary_limit (j := udiag 𝒰 k) (ξ := ξ) (Ultrafilter.of_le (cocompact Z)) (z := id)).exists_enlargement
    fun _ _ _ n => by simp [Points.limit, N.act.const _ n, base n]⟩

namespace Enlargement
variable (𝓔 : Enlargement N k K)

variable {𝓔} {ξ : PartialFieldEmb N.field k}

theorem Over.tendsto (h : 𝓔.Over ξ) {A : L.Sub ι} (a : N.field A) (X : k.Sub ι) :
    Tendsto (fun z => rk (ξ (N.act z A) ⊓ X)) (cocompact Z) (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X))) := 𝓔.tendsto_test (j := .id k) h a X

end Enlargement
end SteinbergRankThree.Constants
