import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField
import AnabelianGeometry.Foundations.Curves.DivisorNorm.PlacesAsPrimes
import AnabelianGeometry.Foundations.Curves.DivisorNorm.OrdersAsMultiplicities
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_algEquiv_sub_self_lt_one {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (O : ValuationSubring A)
    (V : HPlace k L) (hO : O.comap (algebraMap L A) = V.1) (g : A ≃ₐ[L] A)
    (hg : ∀ y, g y ∈ O ↔ y ∈ O) (a : A) (ha : a ∈ O) : O.valuation (g a - a) < 1 := by
  have hdeg : V.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V
  have hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O := by
    intro c
    have := V.2.1 c
    rw [← hO] at this
    exact this
  have hres : ∀ x : L, O.valuation (algebraMap L A x) ≤ 1 →
      ∃ c : k, O.valuation (algebraMap L A x - algebraMap L A (algebraMap k L c)) < 1 := by
    intro x hx
    have hx' : x ∈ V.1 := by
      rw [← hO, ValuationSubring.mem_comap]
      exact (O.valuation_le_one_iff _).1 hx
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ V hdeg hx'
    refine ⟨c, ?_⟩
    rw [← hO] at hc
    have := (valuation_comap_lt_one_iff₁₆ (algebraMap L A) O _).1 hc
    rwa [map_sub] at this
  obtain ⟨c, hc⟩ := towersResA_main (k := k) O hk hres a (Algebra.IsAlgebraic.isAlgebraic a) ha
  set C := algebraMap L A (algebraMap k L c)
  have hgC : g C = C := g.commutes _
  have h1 : O.valuation (g (a - C)) < 1 := valuation_map_lt_one_of_stabilizes O g hg hc
  have e : g a - a = g (a - C) - (a - C) := by
    rw [map_sub, hgC]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

end G
end PadicSections

end
