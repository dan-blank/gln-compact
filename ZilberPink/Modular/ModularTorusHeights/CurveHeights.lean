import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence
import ZilberPink.Modular.ModularTorusHeights.Statement
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.GeneralField.FinitenessAlgebraicity
import ZilberPink.ModularCurves.GeneralField.DescentMain
import ZilberPink.ModularCurves.GeneralField.ModularRelationAlgebraic
import ZilberPink.Modular.ModularTorusHeights.HeightLemmas
import ZilberPink.ModularCurves.Counting.Curve
import ZilberPink.ModularCurves.GaloisOrbits.LargeOrbitsConditional
import ZilberPink.ModularCurves.GaloisOrbits.HeightBound
import ZilberPink.ModularCurves.GeneralField.LargeOrbitsConditional
import ZilberPink.ModularCurves.GeneralField.Specialisation
import ZilberPink.ModularCurves.GeneralField.Algebraicity
import ZilberPink.ModularCurves.LocalCount.Main
import ZilberPink.ModularCurves.Counting.NondegeneracyOfAxSchanuel
import ZilberPink.ModularCurves.AxSchanuel.Main
import ZilberPink.ModularCurves.GeneralField.CoreImplication
import ZilberPink.Modular.ModularTorusHeights.ModularPolynomial
import ZilberPink.Modular.ModularTorusHeights.IsogenyHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open IntermediateField Polynomial Height

noncomputable section

theorem evalEval_eq_eval_map (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

namespace ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds

open Polynomial

noncomputable section

theorem alg_mem (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem hgt_one_complex : IsogenyEstimate.hgt (1 : ℂ) = 0 := by
  have h := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_zpow_eq_abs_mul (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem height_multiset_prod_le_sum (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    IsogenyEstimate.hgt s.prod ≤ (s.map IsogenyEstimate.hgt).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [hgt_one_complex]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [alg_mem]
      exact multiset_prod_mem s fun z hz => (alg_mem z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_mul_le_add a s.prod ha hp
    linarith [ih hs']

theorem height_natCast_le_add_one (a : ℕ) : IsogenyEstimate.hgt (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.height_ratCast_eq_logHeight (a : ℚ)
  have h2 := ZilberPinkModular.MixedModularTorusHeights.H0Rest.logHeight₁_intCast_le (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem roots_mem (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, evalEval_eq_eval_map]

end

end ZilberPinkModular.MixedModularTorusHeights.CurveHeightBounds
