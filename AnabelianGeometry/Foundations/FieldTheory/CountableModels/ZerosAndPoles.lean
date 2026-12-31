import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FiniteZerosPoles

open B

theorem mem_of_root {F : Type} [Field F] (V : ValuationSubring F) {a : F} (p : Polynomial F)
    (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ V) (ha : Polynomial.eval a p = 0) : a ∈ V := by
  have hlift : p ∈ Polynomial.lifts (algebraMap V F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hp
  have hi : IsIntegral V a := by
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, ha]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hy]
  exact y.2

end FiniteZerosPoles
end G
end PadicSections
