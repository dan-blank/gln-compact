import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Polynomial
theorem p6_int {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {a : A} {q : ℕ} (h : 1 < q) (r : R) (e : a ^ q = f r * a) : f.IsIntegralElem a :=
  ⟨X ^ q - C r * X, monic_X_pow_sub ((degree_C_mul_X_le r).trans_lt (by exact_mod_cast h)), by simp [e]⟩
theorem eq_of_value_at_place {p : ℕ} {Y : CharPTower p} {W : ValuationSubring Y.E} (w : IsPlaceTrivialOnConstants Y.k W) {a : Y.E} {c c' : Y.k} (h : Y.HasValueAtPlace₈ W a c) (h' : Y.HasValueAtPlace₈ W a c') : c = c' := by
  have := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right (not_not.2 (w.2 _ (isAlgebraic_algebraMap _).inv))
end ProPGrothendieck.CurveTowers.S
