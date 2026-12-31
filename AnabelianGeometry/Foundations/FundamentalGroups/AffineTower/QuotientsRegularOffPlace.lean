import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.EqualFieldAutomorphisms
import AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.FunctionWithOnePole
import AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteOverRational

noncomputable section

namespace PadicSections
namespace G
namespace QuotientRegularOffPlace

open B

theorem memW {R T : Type} [CommRing R] [Field T] [Algebra R T] (W : ValuationSubring T)
    (hR : ∀ r : R, algebraMap R T r ∈ W) {x : T} (hx : IsIntegral R x) : x ∈ W := by
  have hv := Valuation.valuationSubring.integers W.valuation
  have hL : ∀ c : R, algebraMap R T c ∈ W.valuation.valuationSubring := by
    intro c
    rw [W.valuationSubring_valuation]
    exact hR c
  let φ : R →+* W.valuation.valuationSubring :=
    (algebraMap R T).codRestrict W.valuation.valuationSubring.toSubring hL
  have hi : IsIntegral W.valuation.valuationSubring x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id T) (by ext c; rfl) hx
    simpa using this
  have := hv.mem_of_integral hi
  rw [Valuation.mem_integer_iff] at this
  exact (W.valuation_le_one_iff x).1 this

end QuotientRegularOffPlace
end G
end PadicSections
