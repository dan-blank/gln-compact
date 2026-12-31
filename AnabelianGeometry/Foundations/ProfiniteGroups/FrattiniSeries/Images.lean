import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.Defs

namespace PadicSections
namespace G
namespace FrattiniNormalClosureImage

open LabelledGroupData DatumProjection

theorem groupFrattiniSeries_map : FrattiniSeriesMapEquiv := by
  intro G G' _ _ e l j
  induction j with
  | zero =>
    exact Subgroup.map_top_of_surjective _ e.surjective
  | succ j ih =>
    simp only [groupFrattiniSeries]
    rw [Subgroup.map_normalClosure _ _ e.surjective]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x0, hx0 | hx0, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hx0
        left
        refine ⟨e y, ?_, by simp⟩
        rw [← ih]; exact Subgroup.mem_map_of_mem _ hy
      · obtain ⟨a, ha, c, hc, rfl⟩ := hx0
        right
        refine ⟨e a, ?_, e c, ?_, by simp⟩
        · rw [← ih]; exact Subgroup.mem_map_of_mem _ ha
        · rw [← ih]; exact Subgroup.mem_map_of_mem _ hc
    · rintro (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
      · rw [← ih, Subgroup.mem_map_equiv] at hy
        exact ⟨e.symm y ^ l, Or.inl ⟨_, hy, rfl⟩, by simp⟩
      · rw [← ih, Subgroup.mem_map_equiv] at ha hc
        refine ⟨e.symm a * e.symm c * (e.symm a)⁻¹ * (e.symm c)⁻¹,
          Or.inr ⟨_, ha, _, hc, rfl⟩, by simp⟩

end FrattiniNormalClosureImage
end G
end PadicSections
