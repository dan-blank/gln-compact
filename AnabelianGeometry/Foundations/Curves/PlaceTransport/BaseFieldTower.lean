import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import AnabelianGeometry.Foundations.Curves.PlaceTransport.BaseFieldPlaces

noncomputable section

namespace PadicSections
namespace G
namespace TowerBaseFieldChange

open B HR BaseFieldIsoTransport Pointwise

section Trp

variable {k k' L A : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]
  [Field A] [Algebra L A] (φ : k ≃+* k') (hc : ∀ x, algebraMap k L x = algebraMap k' L (φ x))

theorem over_iff (S : Set (HPlace k L)) (S' : Set (HPlace k' L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S, V.1 = U) ↔ (∃ V ∈ S', V.1 = U))
    (E : Type) [Field E] [Algebra L E] (W : ValuationSubring E) :
    twOverSet k L S E W ↔ twOverSet k' L S' E W := by
  unfold twOverSet
  constructor
  · rintro ⟨V, hV, h⟩
    obtain ⟨V', hV', e⟩ := (hS V.1).1 ⟨V, hV, rfl⟩
    exact ⟨V', hV', h.trans e.symm⟩
  · rintro ⟨V, hV, h⟩
    obtain ⟨V', hV', e⟩ := (hS V.1).2 ⟨V, hV, rfl⟩
    exact ⟨V', hV', h.trans e.symm⟩

include hc in
theorem forall_constants_iff_of_baseIso (E : Type) [Field E] [Algebra L E] (P : E → Prop) :
    (∀ c : k, P (algebraMap L E (algebraMap k L c))) ↔ ∀ c : k', P (algebraMap L E (algebraMap k' L c)) := by
  constructor
  · intro h c
    have := h (φ.symm c)
    rwa [hc, RingEquiv.apply_symm_apply] at this
  · intro h c
    rw [hc]
    exact h _

include hc in
theorem unram_iff (S : Set (HPlace k L)) (S' : Set (HPlace k' L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S, V.1 = U) ↔ (∃ V ∈ S', V.1 = U))
    (E : IntermediateField L A) : twUnramOff k L A S E ↔ twUnramOff k' L A S' E := by
  unfold twUnramOff
  constructor
  · intro h W hW hk ho
    exact h W hW ((forall_constants_iff_of_baseIso φ hc _ (· ∈ W)).2 hk) (fun h' => ho ((over_iff S S' hS _ W).1 h'))
  · intro h W hW hk ho
    exact h W hW ((forall_constants_iff_of_baseIso φ hc _ (· ∈ W)).1 hk) (fun h' => ho ((over_iff S S' hS _ W).2 h'))

end Trp

end TowerBaseFieldChange
end G
end PadicSections
