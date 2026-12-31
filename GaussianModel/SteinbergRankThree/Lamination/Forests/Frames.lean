import GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles
import GaussianModel.SteinbergRankThree.Surface.Frames

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Forests

@[irreducible] noncomputable def move {G : HaarGroup} (g h : G) (ψ : Profile G) : Profile G := (h • ψ).about g⁻¹

@[simp] theorem move_apply (g h : 𝔾) (ψ : Profile 𝔾) (u : 𝔾) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (move (G := no_index 𝔾) g h ψ) u = ψ (h⁻¹ * (u * g)) :=
  (by simp [move] : ∀ (G : HaarGroup) (g h : G) ψ u, move g h ψ u = ψ (h⁻¹ * (u * g))) 𝔾 g h ψ u

@[simp] theorem peak_move {G : HaarGroup} (g h : G) (ψ) : (move g h ψ).peak = ψ.peak := by simp [move]

end Forests

open Forests

variable (K)

end SteinbergRankThree.Lam
