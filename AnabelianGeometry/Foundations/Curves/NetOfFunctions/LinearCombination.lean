import AnabelianGeometry.Foundations.Curves.Nets.TangentMembers
import AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_const_valuation_sub_lt_one₂ (x : HPlace k F) (hdeg : x.deg = 1) (u : F) (hu : x.1.valuation u ≤ 1) :
    ∃ c : k, x.1.valuation (u - algebraMap k F c) < 1 := by
  have hu' : u ∈ x.ring := (x.1.valuation_le_one_iff u).1 hu
  have h1 : (1 : F) ∈ x.ring := x.1.one_mem
  unfold HPlace.deg at hdeg
  have hne : (Submodule.Quotient.mk (⟨1, h1⟩ : x.ring) :
      x.ring ⧸ (x.max).comap x.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h2 : x.1.valuation (1 : F) < 1 := h
    rw [map_one] at h2
    exact lt_irrefl _ h2
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hdeg
    (Submodule.Quotient.mk (⟨u, hu'⟩ : x.ring))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h3 : x.1.valuation (c • (1 : F) - u) < 1 := hc
  refine ⟨c, ?_⟩
  rw [← Valuation.map_neg, neg_sub, Algebra.algebraMap_eq_smul_one]
  exact h3

end

end G
end PadicSections
