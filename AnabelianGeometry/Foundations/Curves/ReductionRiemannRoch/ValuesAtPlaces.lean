import Mathlib
import AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineBUpVal

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem exists_val (x : HPlace κ F) (hdeg : x.deg = 1) {f : F} (hf : f ∈ x.1) :
    ∃ c, HasValueAtPlace x f c := by
  let one : x.ring := ⟨1, x.1.one_mem⟩
  let fr : x.ring := ⟨f, hf⟩
  set M := (x.max).comap x.ring.subtype
  have hq1 : (Submodule.Quotient.mk one : x.ring ⧸ M) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    have h' : x.1.valuation (1 : F) < 1 := h
    rw [map_one] at h'
    exact lt_irrefl _ h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hq1).1 hdeg (Submodule.Quotient.mk fr)
  refine ⟨c, ?_⟩
  have h2 : (Submodule.Quotient.mk (fr - c • one) : x.ring ⧸ M) = 0 := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hc, sub_self]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h2
  have h3 : x.1.valuation (f - c • (1 : F)) < 1 := h2
  rwa [Algebra.smul_def, mul_one] at h3

end GrdNineBUpVal

end G
end PadicSections
