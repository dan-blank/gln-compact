import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.GeneralField.Statements
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.StabiliserLargeOrbit

open WeierstrassCurve.Affine

noncomputable section

theorem mem_range (F : IntermediateField ℚ ℂ) (ι : AlgebraicClosure F →ₐ[F] ℂ) (z : ℂ)
    (hz : IsAlgebraic F z) : ∃ z0 : AlgebraicClosure F, ι z0 = z := by
  have hi : IsIntegral F z := hz.isIntegral
  set f := (minpoly F z).map (algebraMap F (AlgebraicClosure F)) with hf
  have hs : f.Splits := IsAlgClosed.splits f
  have hf0 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  have hr : (f.map (ι : AlgebraicClosure F →+* ℂ)).IsRoot z := by
    rw [hf, Polynomial.map_map, AlgHom.comp_algebraMap_of_tower]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval F z
  obtain ⟨z0, hz0⟩ := hs.mem_range_of_isRoot hf0 hr
  exact ⟨z0, hz0⟩

end

end ZilberPinkModularCurves.G.StabiliserLargeOrbit
