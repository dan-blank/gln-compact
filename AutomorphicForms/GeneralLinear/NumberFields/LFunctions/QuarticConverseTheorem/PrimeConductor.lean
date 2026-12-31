import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.WeilMeasure

open Filter Topology Complex MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Ram
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Converse
open Automorphic (IsChar)
namespace Prime
variable {p : Nat.Primes} {n : ℕ} {s : ℝ} {e g : LocalWeilGroupProdSphere p → ℂ}

abbrev gap (φ : LocalWeilGroupProdSphere p → ℂ) (x : LocalWeilGroupProdSphere p) : ℝ≥0∞ := .ofReal ((φ 1).re - (φ x).re)

theorem meas_gap (h : IsChar n g) : Measurable (gap g) :=
  (continuous_const.sub (continuous_re.comp h.continuous)).measurable.ennreal_ofReal

theorem gap_nonneg (h : IsChar n g) (x) : 0 ≤ (g 1).re - (g x).re := by
  rw [h.map_one, natCast_re]; exact sub_nonneg.2 ((re_le_norm _).trans (h.norm_le x))

theorem cnd_eq_log_mul_lintegral_gap (h : IsChar n g) : cnd g = .ofReal (Real.log (p : ℕ)) *
    (∫⁻ x, gap g x ∂m p 0 + ∫⁻ r in Set.Ioi 1, ∫⁻ x, gap g x ∂prob (LocalRamificationGroup p r)) := by
  rw [cnd, restrict_zero, lintegral_smul_measure, lintegral_add_measure, (descends (p := p)).lintegral_spread (meas_gap h), smul_eq_mul]

end Prime
open GeneralLinearForms.Converse.Prime

end GeneralLinearForms.Converse
