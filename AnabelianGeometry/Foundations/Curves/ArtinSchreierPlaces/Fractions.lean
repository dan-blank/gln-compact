import Mathlib
import AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem exists_eq_bivariateAeval_div (z y : Y)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y)) (x : Y) :
    ∃ α β : k[X][X], BivariateAeval z y β ≠ 0 ∧
      x = BivariateAeval z y α / BivariateAeval z y β := by
  obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.mp (hgen x)
  obtain ⟨α, rfl⟩ := (mem_adjoin_pair_iff_exists_bivariateAeval z y r).mp hr
  obtain ⟨β, rfl⟩ := (mem_adjoin_pair_iff_exists_bivariateAeval z y s).mp hs
  by_cases h0 : BivariateAeval z y β = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hx, h0]; simp
  · exact ⟨α, β, h0, hx⟩

end

end G
end PadicSections
