import Mathlib
import AnabelianGeometry.Foundations.Curves.PointsReconstruction.ZeroOfNonconstant

namespace PadicSections
namespace G
open B

theorem exists_place_valuation_sub_constant_lt_one {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {x : F}
    (hx : Transcendental k x) (c : k) :
    ∃ V : HPlace k F, V.1.valuation (x - algebraMap k F c) < 1 := by
  have hne : x - algebraMap k F c ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hx (h ▸ isAlgebraic_algebraMap c)
  have hh : (x - algebraMap k F c)⁻¹ ∉ Set.range (algebraMap k F) := by
    rintro ⟨a, ha⟩
    apply hx
    have : x = algebraMap k F (a⁻¹ + c) := by
      rw [map_add, map_inv₀, ha, inv_inv, sub_add_cancel]
    exact this ▸ isAlgebraic_algebraMap _
  obtain ⟨V, hVk, hV⟩ := AInfH1_exists (k := k) hh
  have hVt : V ≠ ⊤ := fun e => hV (e ▸ ValuationSubring.mem_top _)
  exact ⟨⟨V, hVk, hVt⟩, AInfH1_lt V hV⟩

end G
end PadicSections
