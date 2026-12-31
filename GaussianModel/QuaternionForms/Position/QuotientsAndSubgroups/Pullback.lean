import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.ContinuousFrobenius
import GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Quotient
import GaussianModel.QuaternionForms.Position.Charts

noncomputable section
namespace QuaternionForms.PreDisc.Obeys
open Set Function Filter Topology MeasureTheory Quaternion Supplement

variable {F F' E D D' ι : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [VField E]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling F' D'} {φ : 𝒪 F →ᵣ 𝒪 F'} {π : ScaledHom D' D} {c : Const F →ᵣ 𝒪 E} {c' : Const F' →ᵣ 𝒪 E}
  {Δ : Disc S} {Z : Shape D} {x : ι → Point c} {x' : ι → Point c'} {a : ι → ℍ}

theorem pull (h : Δ.Obeys Z) (z : Z.H = ⊥) (Δ' : Disc S') (q : S'.NearQuot S φ π) : Δ'.Obeys (Z.pull π) := by
  obtain ⟨Z', k, -⟩ := Δ'.exists_obeys
  obtain ⟨g, e⟩ := h.pull_eq_conj k q z
  exact e ▸ k.conj g

end QuaternionForms.PreDisc.Obeys
