import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part06
import AnabelianGeometry.Foundations.Algebra.MonomialIdeals.Main
import AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Main

noncomputable section

namespace PadicSections.G

open Matrix

theorem prod_X_pow_notMem_span_X_pow {k : Type} [Field k] {g M : ℕ} (hM : 1 ≤ M) :
    (∏ r, (MvPolynomial.X r : MvPolynomial (Fin g) k) ^ (M - 1)) ∉
      Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M) := by
  classical
  intro h
  let φ : MvPolynomial (Fin g) k →+* MvPowerSeries (Fin g) k :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hφX : ∀ j, φ (MvPolynomial.X j) = MvPowerSeries.X j := fun j => MvPolynomial.coe_X j
  have h1 := Ideal.mem_map_of_mem φ h
  rw [Ideal.map_span, ← Set.range_comp, map_prod] at h1
  have e2 : ((⇑φ) ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M) =
      fun j => (MvPowerSeries.X j : MvPowerSeries (Fin g) k) ^ M := by
    ext1 j
    simp only [Function.comp_apply, map_pow, hφX]
  rw [e2] at h1
  simp only [map_pow, hφX] at h1
  exact prod_X_pow_pred_notMem_span_X_pow (k := k) hM h1

end PadicSections.G
