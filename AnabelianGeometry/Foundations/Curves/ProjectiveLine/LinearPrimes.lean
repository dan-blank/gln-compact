import Mathlib
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncLinearPrimes

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero

variable {k : Type} [Field k]

theorem isFunField : B.IsFunField k (RatFunc k) := by
  have hT : Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X
  have hC : ∀ c : k, IsAlgebraic k (RatFunc.C c : RatFunc k) := fun c => by
    rw [← RatFunc.algebraMap_eq_C]; exact isAlgebraic_algebraMap c
  have hX : ¬ ∃ c, (RatFunc.X : RatFunc k) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hT (hc ▸ hC c)
  refine ⟨⟨{RatFunc.X}, ?_⟩, ⟨RatFunc.X, hT, RatFunc.isAlgebraic_adjoin_simple_X' _ hX⟩, ?_⟩
  · rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  · intro a ha
    by_contra hn
    refine RatFunc.transcendental_of_ne_C a ?_ ha
    rintro ⟨c, rfl⟩
    exact hn ⟨c, (RatFunc.algebraMap_eq_C (K := k)) ▸ rfl⟩

open KummerReductionSourceData

end RatFuncLinearPrimes
end G
end PadicSections
