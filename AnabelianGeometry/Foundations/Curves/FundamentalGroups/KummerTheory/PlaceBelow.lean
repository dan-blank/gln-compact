import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs

noncomputable section

namespace PadicSections
namespace K
namespace PlaceBelowLocalPower

theorem resid {Om F : Type} [Field Om] [Field F] [Algebra Om F] (V : B.HPlace Om F)
    (hd : V.deg = 1) (s : F) (hs : V.1.valuation s = 1) :
    ∃ c : Om, c ≠ 0 ∧ V.1.valuation (s - algebraMap Om F c) < 1 := by
  have hs' : s ∈ V.1 := (V.1.valuation_le_one_iff s).1 hs.le
  have h1 : (1 : F) ∈ V.1 := V.1.one_mem
  let q := Submodule.Quotient.mk (p := (V.max).comap V.ring.subtype)
  have hq1 : q (⟨1, h1⟩ : V.ring) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    have : V.1.valuation 1 < 1 := h0
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hq1).1 hd (q ⟨s, hs'⟩)
  have hmem : (⟨s, hs'⟩ - c • ⟨1, h1⟩ : V.ring) ∈ (V.max).comap V.ring.subtype := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    change q ⟨s, hs'⟩ - c • q ⟨1, h1⟩ = 0
    rw [hc, sub_self]
  rw [Submodule.mem_comap] at hmem
  have hlt : V.1.valuation (s - c • (1 : F)) < 1 := hmem
  rw [Algebra.smul_def, mul_one] at hlt
  refine ⟨c, ?_, hlt⟩
  rintro rfl
  rw [map_zero, sub_zero, hs] at hlt
  exact lt_irrefl _ hlt

end PlaceBelowLocalPower
end K
end PadicSections

end
