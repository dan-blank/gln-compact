import GaussianModel.QuaternionForms.ValuedField.Field
import GaussianModel.QuaternionForms.Rings.Subring

noncomputable section
namespace QuaternionForms.Limit.Chain
open GaussianFoundations.Laurent Set Function Filter Topology

variable {B K T : Type} [VField B] [VField K] [VField T]

theorem exists_through (ψ : K →ᵥ B) (φ : T →ᵥ B) (h : ∀ a, φ a ∈ range ψ) : ∃ χ : T →ᵥ K, ∀ a, ψ (χ a) = φ a := by
  choose f e using h
  have i : Injective ψ := ψ.toOpHom.injective
  exact ⟨⟨⟨⟨⟨⟨f, i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩, i (by simp [e]), fun _ _ => i (by simp [e])⟩, fun _ _ => i (by simp [e]),
    fun a => (ψ.rank_map (f a)).symm.trans (by simp [e])⟩, fun a => (ψ.v_map (f a)).symm.trans (by simp [e])⟩, e⟩

end QuaternionForms.Limit.Chain
