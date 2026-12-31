import AnabelianGeometry.Foundations.Heights.FunctionFields.Ultrametric

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem finite_places_valuation_lt_one₂ (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hd : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D) {f : F} (hf : f ≠ 0) :
    {V : HPlace k F | V.1.valuation f < 1}.Finite := by
  refine (ChosenPrincipalDivisor (k := k) f).support.finite_toSet.subset fun V hV => ?_
  have := (valuation_lt_one_iff_placeOrder_pos hu hd V hf).1 hV
  rw [placeOrder_eq_chosenPrincipalDivisor] at this
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  omega

end

end Sa
end G
end PadicSections
