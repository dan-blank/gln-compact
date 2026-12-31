import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem FinitelyGeneratedDefinitionField.fg {K k : Type} [Field K] [Field k] [Algebra K k]
    (hs : ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) (K₁ : IntermediateField K k)
    [FiniteDimensional K K₁] : ∃ s : Finset K₁, Subfield.closure (s : Set K₁) = ⊤ := by
  obtain ⟨s, hs⟩ := hs
  let b := Module.finBasis K K₁
  refine ⟨s.image (algebraMap K K₁) ∪ Finset.univ.image b, ?_⟩
  set S := Subfield.closure ((s.image (algebraMap K K₁) ∪ Finset.univ.image b : Finset K₁) : Set K₁)
  have hK : ∀ c : K, algebraMap K K₁ c ∈ S := by
    have hle : Subfield.closure (s : Set K) ≤ S.comap (algebraMap K K₁) := by
      rw [Subfield.closure_le]
      intro c hc
      exact Subfield.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))
    intro c
    exact hle (hs ▸ Subfield.mem_top c)
  have hb : ∀ i, b i ∈ S := fun i => Subfield.subset_closure (by simp)
  rw [eq_top_iff]
  intro x _
  rw [← b.sum_repr x]
  refine Subfield.sum_mem _ (fun i _ => ?_)
  rw [Algebra.smul_def]
  exact Subfield.mul_mem _ (hK _) (hb i)

end PadicSections.G.Mv
