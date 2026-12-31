import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem valuationSubring_comap_ringEquiv_ne_top₂ {E : Type} [Field E] (φ : E ≃+* E) (W : ValuationSubring E)
    (h : W ≠ ⊤) : W.comap φ.toRingHom ≠ ⊤ := by
  intro h'
  apply h
  ext a
  refine ⟨fun _ => ValuationSubring.mem_top a, fun _ => ?_⟩
  have : φ.symm a ∈ W.comap φ.toRingHom := h' ▸ ValuationSubring.mem_top _
  simpa using this

end

end G
end PadicSections

end
