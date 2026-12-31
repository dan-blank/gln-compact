import GaussianModel.MaassForms.AnchoredMultipliers.Charts
import GaussianModel.MaassForms.RichFields.ExactIsomorphism
import GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] {V ι : Type} [Fintype V] [DecidableEq V] [Finite ι] {kind : V → Bool}

def trace : Form V →ₗ[ℝ] ℝ where
  toFun q := ∑ v, q (axis v)
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

def Close (ε : ℝ) (q q' : Form V) : Prop := ∀ v w, |coeff q v w - coeff q' v w| ≤ ε

namespace Geometry
variable (𝔊 : Geometry Ω kind)

structure Exact : Prop where
  swap {ι : Type} [Finite ι] (X : Ω.Sub ι) (g) : ∃ Θ, 𝔊.Dep ∅ Θ ∧ IsPacking Θ ∧ turn Θ X = perm g X
  small : ∃ k, k ≤ 𝔊.Dep ∅ ∧ k ≤ 𝔊.small ∧ k.HasPackings ∧ k.Swaps 𝔊.small

end Geometry

end Maass.Anchored
