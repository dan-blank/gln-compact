import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace G
namespace PlaceZerosFinite

open B

theorem zeros_finite {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : IsFunField k L) {f : L} (hf : f ≠ 0) :
    {V : HPlace k L | V.1.valuation f < 1}.Finite := by
  obtain ⟨-, hU, hD, -, -, -, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨D, hDf⟩ := hD f hf
  refine (D.support.finite_toSet).subset ?_
  intro V hV
  obtain ⟨t, ht⟩ := hU V
  have h := hDf V t ht
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, zpow_zero] at h
  rw [Set.mem_ofPred_eq, h] at hV
  exact lt_irrefl _ hV

end PlaceZerosFinite
end G
end PadicSections
