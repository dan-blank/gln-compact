import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Fractions
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityValuation
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.IntegralElements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem valuation_aeval_eq_one_of_sub_const [IsAlgClosed k] (V : B.HPlace k Y) (z : Y)
    (h1 : ∀ a : k, V.1.valuation (z - algebraMap k Y a) = 1) (g : k[X]) (hg : g ≠ 0) :
    V.1.valuation (aeval z g) = 1 := by
  have hroots := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := g))
  rw [← hroots, map_mul, aeval_C, map_mul,
    place_valuation_algebraMap_eq_one₉ V _ (leadingCoeff_ne_zero.mpr hg), one_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  simp only [Multiset.mem_map, Function.comp] at hx
  obtain ⟨a, -, rfl⟩ := hx
  simp [h1]

end

end G
end PadicSections
