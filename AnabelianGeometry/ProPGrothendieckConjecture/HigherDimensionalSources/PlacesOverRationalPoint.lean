import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open Polynomial IntermediateField
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {W : ValuationSubring Ω} (h : ∀ c, algebraMap E Ω c ∈ W)
include h
theorem aeval_mem_valuationSubring₅ {t : Ω} (m : t ∈ W) (q : E[X]) : aeval t q ∈ W := by
  rw [aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (h _) (pow_mem m i)
theorem eq_zero_of_valuation_algebraMap_lt_one₂ {c : E} (l : W.valuation (algebraMap E Ω c) < 1) : c = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (map_eq_zero _).1 (· (map_inv₀ (algebraMap E Ω) c ▸ h _) |>.elim)
variable {t : Ω} {a : E} (l : W.valuation (t - algebraMap E Ω a) < 1)
include l
theorem coordinate_mem_valuationSubring : t ∈ W := by simpa using add_mem ((W.valuation_le_one_iff _).1 l.le) (h a)
theorem valuation_aeval_sub_eval_lt_one₆ (q : E[X]) : W.valuation (aeval t q - algebraMap E Ω (q.eval a)) < 1 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  rw [← aeval_C t, ← map_sub, e, map_mul, map_mul, map_sub, aeval_X, aeval_C]
  exact mul_lt_one_of_lt_of_le l (W.valuation_le_one ⟨_, aeval_mem_valuationSubring₅ h (coordinate_mem_valuationSubring h l) r⟩)
theorem valuation_aeval_lt_one_iff (q : E[X]) : W.valuation (aeval t q) < 1 ↔ q.eval a = 0 :=
  ⟨fun o => eq_zero_of_valuation_algebraMap_lt_one₂ h (by simpa using W.valuation.map_sub_lt o (valuation_aeval_sub_eval_lt_one₆ h l q)), fun e => by simpa [e] using valuation_aeval_sub_eval_lt_one₆ h l q⟩
variable (n : Transcendental E t)
include n
theorem exists_valuation_sub_algebraMap_lt_one₆ {w} (b : w ∈ E⟮t⟯) (m : w ∈ W) : ∃ c, W.valuation (w - algebraMap E Ω c) < 1 := by
  obtain ⟨y, e⟩ := (RatFunc.algEquivOfTranscendental t n).surjective ⟨w, b⟩
  obtain rfl := (RatFunc.algEquivOfTranscendental_apply t n y).symm.trans (congrArg Subtype.val e)
  have d0 : aeval t y.denom ≠ 0 := fun z => n ⟨_, y.denom_ne_zero, z⟩
  have d : y.denom.eval a ≠ 0 := fun o => not_isUnit_X_sub_C a (y.isCoprime_num_denom.isUnit_of_dvd' (dvd_iff_isRoot.2 ((valuation_aeval_lt_one_iff h l _).1 (by
    rw [← mul_div_cancel₀ (aeval t y.num) d0, map_mul]; exact mul_lt_one_of_lt_of_le ((valuation_aeval_lt_one_iff h l _).2 o) (W.valuation_le_one ⟨_, m⟩)))) (dvd_iff_isRoot.2 o))
  refine ⟨y.num.eval a / y.denom.eval a, ?_⟩
  rw [div_sub' d0, map_div₀, ((W.valuation_le_one_iff _).2 (aeval_mem_valuationSubring₅ h (coordinate_mem_valuationSubring h l) _)).eq_of_not_lt (mt (valuation_aeval_lt_one_iff h l y.denom).1 d), div_one, ← aeval_C t, ← map_mul, ← map_sub, valuation_aeval_lt_one_iff h l]
  simp [mul_div_cancel₀ _ d]
variable {ι : Type} [Fintype ι] {z c : ι → Ω} (m : ∀ i, z i ∈ W) (d : ∀ e : ι → E, W.valuation (∑ i, algebraMap E Ω (e i) * z i) < 1 → e = 0) (b : ∀ i, c i ∈ E⟮t⟯)
include m d b
end ProPGrothendieck.HigherDimensionalSources
