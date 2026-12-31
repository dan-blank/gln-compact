import Mathlib
import AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy

noncomputable section

namespace PadicSections
namespace G
namespace InfinitelyManyPlacesLemmas

open Polynomial

theorem conj {K : Type} [Field K] (s s' : ValuationSubring (HE.Cl K))
    (h : HE.below s = HE.below s') : ∃ g : HE.GK K, HE.act g s = s' := by
  have hc : s.comap (⊥ : IntermediateField K (HE.Cl K)).val.toRingHom =
      s'.comap (⊥ : IntermediateField K (HE.Cl K)).val.toRingHom := by
    ext x
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp x.2
    have := congrArg (fun V => k ∈ V) h
    simp only [HE.below, ValuationSubring.mem_comap] at this
    simp only [ValuationSubring.mem_comap]
    change (x : HE.Cl K) ∈ s ↔ (x : HE.Cl K) ∈ s'
    rw [← hk]
    exact Iff.of_eq this
  obtain ⟨g, -, hg⟩ := valuationSubringsConjugate_holds K ⊥ s s' hc
  exact ⟨g, hg⟩

end InfinitelyManyPlacesLemmas
end G
end PadicSections
