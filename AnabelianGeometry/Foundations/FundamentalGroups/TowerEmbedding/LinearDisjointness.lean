import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.TensorProductDomain

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem linearDisjoint_of_isSeparable_of_algClosedIn {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : IntermediateField K Ω)
    (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) (B : IntermediateField K Ω)
    [Algebra.IsSeparable K B] : B.LinearDisjoint A := by
  rw [IntermediateField.linearDisjoint_iff]
  apply Submodule.LinearDisjoint.of_linearDisjoint_fg_left
  intro M' hM' hfg
  obtain ⟨S, rfl⟩ := hfg
  have hSB : (S : Set Ω) ⊆ B := fun x hx => hM' (Submodule.subset_span hx)
  have hSi : ∀ x ∈ (S : Set Ω), IsIntegral K x := fun x hx =>
    (Algebra.IsSeparable.isSeparable K (⟨x, hSB hx⟩ : B)).isIntegral.map B.val
  let E := IntermediateField.adjoin K (S : Set Ω)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hSi
  have hEB : E ≤ B := IntermediateField.adjoin_le_iff.2 hSB
  have : Algebra.IsSeparable K E :=
    Algebra.IsSeparable.of_algHom _ _ (IntermediateField.inclusion hEB)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
  have hβi : IsIntegral K (E.val β) := (IsIntegral.of_finite K β).map E.val
  have hle : Submodule.span K (S : Set Ω) ≤
      (IntermediateField.adjoin K {E.val β}).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    intro s hs
    have hsE : s ∈ E := IntermediateField.subset_adjoin K _ hs
    have h1 : (⟨s, hsE⟩ : E) ∈ IntermediateField.adjoin K {β} := by rw [hβ]; trivial
    have h2 : E.val ⟨s, hsE⟩ ∈ (IntermediateField.adjoin K {β}).map E.val :=
      ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    exact h2
  have hd := linearDisjoint_adjoin_simple_of_isIntegral A hA hβi
  rw [IntermediateField.linearDisjoint_iff] at hd
  exact Submodule.LinearDisjoint.of_le_left_of_flat hd hle

end G
end PadicSections
