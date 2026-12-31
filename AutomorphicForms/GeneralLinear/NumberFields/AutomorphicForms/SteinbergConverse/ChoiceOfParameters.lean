import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
namespace ParameterChoice
lemma pick {n δ d m s lq ll : ℝ} (lc : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 ≤ d) (hs : 0 ≤ s) (hm : 0 < m) (hq : 0 < lq) (hl : 0 < ll)
    (h : 4 * d * (s + 4) / m ≤ δ / (16 * n)) : ∃ x₀ ≥ (0 : ℝ), ∀ x ≥ x₀, ∃ j t : ℕ, j * lq * n ≤ (1 - δ / 8) * x ∧ 4 * (s + 4) * x ≤ t * ll ∧
      lc + ll * (d * t / m) - j * lq < (1 - δ / 4) * -x / n := by
  have w : 0 < δ / (16 * n) := by positivity
  refine ⟨|lc + ll * d / m + lq| / (δ / (16 * n)), by positivity, fun x hx => ?_⟩
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have e0 := (le_abs_self _).trans ((div_le_iff₀ w).1 hx)
  have p : 0 ≤ (1 - δ / 8) * x := mul_nonneg (by linarith) x0
  refine ⟨⌊(1 - δ / 8) * x / n / lq⌋₊, ⌈4 * (s + 4) * x / ll⌉₊, ?_, (div_le_iff₀ hl).1 (Nat.le_ceil _), ?_⟩
  · exact (le_div_iff₀ (by linarith)).1 ((le_div_iff₀ hq).1 (Nat.floor_le (by positivity)))
  · have a := (div_lt_iff₀ hq).1 (Nat.lt_floor_add_one ((1 - δ / 8) * x / n / lq))
    have b : (⌈4 * (s + 4) * x / ll⌉₊ : ℝ) ≤ _ := (Nat.ceil_lt_add_one (by positivity)).le
    have c : ll * (d * ⌈4 * (s + 4) * x / ll⌉₊ / m) ≤ ll * (d * (4 * (s + 4) * x / ll + 1) / m) := by gcongr
    have c' : ll * (d * (4 * (s + 4) * x / ll + 1) / m) = 4 * d * (s + 4) / m * x + ll * d / m := by field_simp
    have f := mul_le_mul_of_nonneg_right h x0
    have g : (1 - δ / 4) * -x / n = 2 * (x * (δ / (16 * n))) - (1 - δ / 8) * x / n := by field_simp; ring
    nlinarith
end ParameterChoice

end GeneralLinearForms.Steinberg
