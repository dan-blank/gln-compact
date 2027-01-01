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
variable (n : Transcendental E t)
include n
variable {ι : Type} [Fintype ι] {z c : ι → Ω} (m : ∀ i, z i ∈ W) (d : ∀ e : ι → E, W.valuation (∑ i, algebraMap E Ω (e i) * z i) < 1 → e = 0) (b : ∀ i, c i ∈ E⟮t⟯)
include m d b
end ProPGrothendieck.HigherDimensionalSources
