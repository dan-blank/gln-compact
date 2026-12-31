import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Curves.AbelianHurwitz.Step

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem exists_place_comap_eq₆ (V : HPlace k F) :
    ∃ W : HPlace k E, W.1.comap (algebraMap F E) = V.1 := by
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₀ (algebraMap F E) V.1
  refine ⟨⟨W, fun c => ?_, ?_⟩, hW⟩
  · rw [IsScalarTower.algebraMap_apply k F E, ← ValuationSubring.mem_comap, hW]
    exact V.2.1 c
  · rintro rfl
    apply V.2.2
    rw [← hW]
    ext x
    simp

end G
end PadicSections
