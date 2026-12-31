import AutomorphicForms.UnramifiedPlaces.BasedRings.WithPoints.Defs
set_option autoImplicit false
open Filter Topology MeasureTheory MonoidAlgebra
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
theorem trace_adams_eq_powerSum {n} (y : Fin n → Circle) (k : ℤ) : tr (ad k (ms y)) = ∑ j, (y j : ℂ) ^ k := by simp [tr, ad, ms]; rfl
theorem adams_pointSum {n} (y : Fin n → Circle) (k : ℤ) : ad k (ms y) = ms (y ^ k) := by simp [ad, ms]
theorem ad_one (a : PointCoefficients) : ad 1 a = a := DFunLike.congr_fun (show ad 1 = .id _ from ringHom_ext (by simp [ad]) (by simp [ad])) a
theorem tr_neg (a : PointCoefficients) : tr (ad (-1) a) = conj (tr a) := DFunLike.congr_fun (show tr.comp (ad (-1)) = (starRingEnd ℂ).comp tr from ringHom_ext (by simp [ad, tr])
  fun m => by simp [ad, tr]; exact (Circle.coe_inv m).symm.trans (Circle.coe_inv_eq_conj m)) a
theorem tr_le {n} (y : Fin n → Circle) : ‖tr (ms y)‖ ≤ n := by
  rw [← ad_one (ms y), trace_adams_eq_powerSum]; exact (norm_sum_le _ _).trans (by simp [Circle.norm_coe])
end UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
