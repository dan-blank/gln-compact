import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.ThreeEigenvalues
import GaussianModel.RankTwo.Automorphic.Covers.Characters

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Module Polynomial
open Automorphic (IsChar isChar_trace isChar_one_iff isChar_const)
open scoped ComplexInnerProductSpace
variable {K V : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {k : K} {x y z : ℂ}

namespace Rep
variable (τ : Rep K V)

def restrict (W : Submodule ℂ V) (h : ∀ k, ∀ v ∈ W, τ k v ∈ W) : Rep K W where
  hom := ⟨⟨fun k => (τ k).restrict (h k), by ext; simp⟩, fun _ _ => by ext; simp⟩
  continuous := continuous_clm_apply.2 fun v => (τ.continuous.clm_apply continuous_const).subtype_mk _
  star_eq k := ((ContinuousLinearMap.eq_adjoint_iff ..).2 fun u v => by simpa using (τ.inner_inv k⁻¹ u v).symm).symm

variable [CompactSpace K] [Nontrivial V]

end Rep
end SteinbergRankThree.Analysis.Image
