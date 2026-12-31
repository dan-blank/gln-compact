import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorModification.Statements
import AnabelianGeometry.Foundations.Curves.ReducedDivisors.ShiftedOrders
import AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

namespace PadicSections
namespace G
namespace PencilLocalOrders

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem loc (V : HPlace k F) (t : F) (ht : IsUnif V t) {h f : F} {H R : HDiv k F} (c : k)
    (hf : f = h - algebraMap k F c) (hH : IsDivOf k F h H) (hR : IsDivOf k F f R) :
    (H V < 0 → R V = H V) ∧ (0 ≤ H V → 0 ≤ R V) ∧
      (0 ≤ H V → ¬ V.1.valuation f < 1 → R V = 0) := by
  have t0 := Voc_unif_ne_zero V ht
  have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn hnot => ?_⟩
  · have h1 : 1 < V.1.valuation h := by
      rw [hH V t ht]
      have := (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1 (a := H V) (b := 0)).not.2 (by omega)
      rw [zpow_zero, not_le] at this
      exact this
    have e : V.1.valuation f = V.1.valuation h := by
      rw [hf]; exact Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hc h1)
    rw [hR V t ht, hH V t ht] at e
    exact le_antisymm ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 e.ge) ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 e.le)
  · have h1 : V.1.valuation h ≤ 1 := by
      rw [hH V t ht, ← zpow_zero (V.1.valuation t)]
      exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).2 hn
    have h2 : V.1.valuation f ≤ 1 := by
      rw [hf]; exact (Valuation.map_sub _ _ _).trans (max_le h1 hc)
    rw [hR V t ht, ← zpow_zero (V.1.valuation t)] at h2
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 h2
  · have h1 : V.1.valuation h ≤ 1 := by
      rw [hH V t ht, ← zpow_zero (V.1.valuation t)]
      exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).2 hn
    have h2 : V.1.valuation f ≤ 1 := by
      rw [hf]; exact (Valuation.map_sub _ _ _).trans (max_le h1 hc)
    have h3 : V.1.valuation f = 1 := le_antisymm h2 (not_lt.1 hnot)
    rw [hR V t ht, ← zpow_zero (V.1.valuation t)] at h3
    exact le_antisymm ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 h3.ge) ((zpow_le_zpow_iff_of_ne_zero_of_lt_one t0 ht.1).1 h3.le)

end PencilLocalOrders

open B V

end G
end PadicSections
