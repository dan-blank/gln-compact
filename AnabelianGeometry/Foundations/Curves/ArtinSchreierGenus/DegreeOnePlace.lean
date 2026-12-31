import Mathlib
import AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.RiemannRochMembership
noncomputable section
open Classical
namespace PadicSections.G.ResidueSpanTwo
open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem resid (V : HPlace k F) (hd : V.deg = 1) {x : F} (hx : x ∈ V.1) :
    ∃ c : k, V.1.valuation (x - algebraMap k F c) < 1 := by
  have h1 : Module.finrank k (V.ring ⧸ (V.max).comap V.ring.subtype) = 1 := hd
  let o : V.ring ⧸ (V.max).comap V.ring.subtype := Submodule.Quotient.mk ⟨1, V.1.one_mem⟩
  have ho : o ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
    have : V.1.valuation (1 : F) < 1 := h
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' o ho).1 h1 (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have h2 : V.1.valuation (c • (1 : F) - x) < 1 := hc
  refine ⟨c, ?_⟩
  rw [Valuation.map_sub_swap]
  rwa [Algebra.smul_def, mul_one] at h2

end PadicSections.G.ResidueSpanTwo
