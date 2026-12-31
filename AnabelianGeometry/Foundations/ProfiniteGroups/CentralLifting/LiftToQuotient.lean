import AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.SeparatingCharacters
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation
import AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Part01
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.UnitOrder
import AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem monoidHom_ext_of_isOpen_ker_of_dense {d : ℕ} (x : Fin d → E)
    (hx : Dense ((Subgroup.closure (Set.range x) : Subgroup E) : Set E))
    {Q : Type} [Group Q] (α β : E →* Q) (hα : IsOpen (α.ker : Set E))
    (hβ : IsOpen (β.ker : Set E)) (h : ∀ i, α (x i) = β (x i)) : α = β := by
  let S : Subgroup E := MonoidHom.eqLocus α β
  have hSo : IsOpen (S : Set E) := by
    apply Subgroup.isOpen_mono (H₁ := α.ker ⊓ β.ker)
    · intro g hg
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg
      show α g = β g
      rw [hg.1, hg.2]
    · exact hα.inter hβ
  have hSc : IsClosed (S : Set E) := Subgroup.isClosed_of_isOpen S hSo
  have hle : Subgroup.closure (Set.range x) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hall : ∀ g, g ∈ S := by
    intro g
    have h1 : closure ((Subgroup.closure (Set.range x) : Subgroup E) : Set E) ⊆ (S : Set E) :=
      closure_minimal hle hSc
    rw [hx.closure_eq] at h1
    exact h1 (Set.mem_univ g)
  ext g
  exact hall g

end

end G
end PadicSections
