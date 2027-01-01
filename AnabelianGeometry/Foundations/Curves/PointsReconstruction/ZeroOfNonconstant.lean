import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
open B

theorem AInfH1_exists {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {h : F}
    (hh : h ∉ Set.range (algebraMap k F)) :
    ∃ V : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ V) ∧ h ∉ V := by
  have hni : h ∉ (integralClosure k F).toSubring := by
    intro hm
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := integralClosure k F)).2 ⟨h, hm⟩
    exact hh ⟨c, by simpa using congrArg Subtype.val hc⟩
  obtain ⟨V, hV, hhV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hni
  exact ⟨V, fun c => hV ((integralClosure k F).algebraMap_mem c), hhV⟩

theorem AInfH1_lt {F : Type} [Field F] (V : ValuationSubring F) {y : F} (hy : y⁻¹ ∉ V) :
    V.valuation y < 1 := by
  rw [← V.valuation_le_one_iff, map_inv₀] at hy
  by_contra h
  exact hy (inv_le_one_of_one_le₀ (not_lt.1 h))

end G
end PadicSections
