import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.ReductionOfPlaces
import AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ConstantGenericPlacesExist : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    (∀ V : HPlace k L, ∃ P : HPlace A F, P.1.comap (algebraMap L F) = V.1) ∧
    ∃ P : HPlace A F, ∀ a : L,
      P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1

theorem twUnramOff_of_places_subset {k K L A : Type} [Field k] [Field K] [Field L] [Algebra k L]
    [Algebra K L] [Field A] [Algebra L A]
    (hKk : ∀ b : K, ∃ c : k, algebraMap K L b = algebraMap k L c)
    (S : Set (HPlace k L)) (S' : Set (HPlace K L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S', V.1 = U) → (∃ V ∈ S, V.1 = U))
    (E : IntermediateField L A) (h : twUnramOff K L A S' E) : twUnramOff k L A S E := by
  intro W hW hk hnot
  refine h W hW (fun b => ?_) (fun ⟨V, hV, hWV⟩ => hnot ?_)
  · obtain ⟨c, hc⟩ := hKk b
    rw [hc]; exact hk c
  · obtain ⟨V', hV', e⟩ := hS _ ⟨V, hV, rfl⟩
    exact ⟨V', hV', hWV.trans e.symm⟩

end G
end PadicSections
