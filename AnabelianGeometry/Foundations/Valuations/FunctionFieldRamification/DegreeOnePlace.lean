import Mathlib
import AnabelianGeometry.Foundations.Curves.UnramifiedCovers.IntermediateCover

noncomputable section

namespace PadicSections
namespace G

open Polynomial B

theorem exists_const_valuation_sub_lt_one_of_deg_one {k F : Type} [Field k] [Field F] [Algebra k F] (V : HPlace k F)
    (hdeg : V.deg = 1) (b : F) (hb : b ∈ V.1) :
    ∃ c : k, V.1.valuation (b - algebraMap k F c) < 1 := by
  unfold HPlace.deg at hdeg
  have h1mem : (1 : F) ∈ V.ring := V.1.one_mem
  have hbmem : b ∈ V.ring := hb
  let q1 : V.ring ⧸ (V.max).comap V.ring.subtype := Submodule.Quotient.mk ⟨1, h1mem⟩
  have hq1 : q1 ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    change V.1.valuation 1 < 1 at h
    simp at h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' q1 hq1).1 hdeg
    (Submodule.Quotient.mk ⟨b, hbmem⟩)
  refine ⟨c, ?_⟩
  have h0 : (Submodule.Quotient.mk (⟨b, hbmem⟩ - c • ⟨1, h1mem⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) = 0 := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ← hc, sub_self]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  change V.1.valuation (b - c • (1 : F)) < 1 at h0
  rwa [Algebra.smul_def, mul_one] at h0

end G
end PadicSections
