import Mathlib
import AnabelianGeometry.Foundations.Valuations.Specialization.MaximalIdeals
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.OpenSubgroupFixedField
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.FixedFieldLemmas
noncomputable section
open Classical PadicSections.B IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.SpecializationFixedPoints
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [IsAlgClosure L A]
theorem cont {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : H →* (A ≃ₐ[L] A))
    (hop : ∀ x, IsOpen {h | π h x = x}) : Continuous π := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L A U).1 hU
  let b := Module.finBasis L E
  have : (⋂ i, {h | π h (b i) = b i}) ∈ nhds (1 : H) :=
    (isOpen_iInter_of_finite fun i => hop _).mem_nhds (by simp)
  refine Filter.mem_map.2 (Filter.mem_of_superset this fun h hh => hEU ?_)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hh
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this, map_sum]
  simp [hh]
end PadicSections.G.FunctionFieldLanglands.SpecializationFixedPoints
