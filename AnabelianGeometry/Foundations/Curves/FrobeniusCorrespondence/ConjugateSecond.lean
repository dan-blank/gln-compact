import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

omit [Fact p.Prime] in
theorem absoluteGalois_apply_mem_kSet {E : Type} [Field E] (g : GK E) {c : Cl E} (hc : c ∈ kSet (K := E) p) :
    g c ∈ kSet (K := E) p := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← map_pow, h]⟩

end HE
end G
end PadicSections

end
