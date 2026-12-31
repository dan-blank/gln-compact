import Mathlib
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.SplittingRamificationStatement

noncomputable section

namespace PadicSections
namespace G
namespace InertiaFixesOffFinite

open NumberField IsDedekindDomain Polynomial

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem int_mem (w : ValuationSubring K) (a : 𝓞 K) : (a : K) ∈ w := by
  have h1 : IsIntegral ℤ (a : K) := RingOfIntegers.isIntegral_coe a
  have h2 : IsIntegral w (a : K) := h1.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := K)).mp h2
  rw [← hy]
  exact y.2

private def phi (w : ValuationSubring K) : 𝓞 K →+* w :=
  (algebraMap (𝓞 K) K).codRestrict w (fun a => int_mem w a)

private def pr (w : ValuationSubring K) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal w).comap (phi w)

omit [NumberField K] in
private theorem mem_centerIdeal_iff (w : ValuationSubring K) (a : 𝓞 K) :
    a ∈ pr w ↔ w.valuation (a : K) < 1 := by
  unfold pr
  rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

omit [NumberField K] in
private theorem val_one (w : ValuationSubring K) (a : 𝓞 K) (ha : a ∉ pr w) :
    w.valuation (a : K) = 1 := by
  rw [mem_centerIdeal_iff] at ha
  exact le_antisymm ((w.valuation_le_one_iff _).mpr (int_mem w a)) (not_lt.mp ha)

private theorem centerIdeal_ne_bot_of_ne_top (w : ValuationSubring K) (hw : w ≠ ⊤) : pr w ≠ ⊥ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb' : b ∉ pr w := by
    rw [h, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  rw [← w.valuation_le_one_iff, map_div₀]
  have e1 : w.valuation (algebraMap (𝓞 K) K b) = 1 := val_one w b hb'
  rw [e1, div_one, w.valuation_le_one_iff]
  exact int_mem w a

private def hv (w : ValuationSubring K) (hw : w ≠ ⊤) : HeightOneSpectrum (𝓞 K) where
  asIdeal := pr w
  isPrime := by unfold pr; infer_instance
  ne_bot := centerIdeal_ne_bot_of_ne_top w hw

private theorem le_w (w : ValuationSubring K) (hw : w ≠ ⊤) :
    HeightOneSpectrum.valuationSubringAtPrime K (hv w hw) ≤ w := by
  rintro x ⟨a, s, hs, rfl⟩
  have e1 : w.valuation (algebraMap (𝓞 K) K s) = 1 := val_one w s hs
  rw [← w.valuation_le_one_iff, map_mul, map_inv₀, e1, inv_one, mul_one, w.valuation_le_one_iff]
  exact int_mem w a

omit [NumberField K] in
private theorem coeff_mem' {P : K[X]} {v : ValuationSubring K}
    (hv : v ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v}) (i : ℕ) : P.coeff i ∈ v := by
  by_cases hi : i ∈ P.support
  · by_contra h
    exact hv (Set.mem_biUnion hi h)
  · rw [Polynomial.notMem_support_iff.mp hi]; exact v.zero_mem

omit [NumberField K] in
private theorem aeval_mem (w : ValuationSubring (HE.Cl K)) {P : K[X]}
    (hP : HE.below w ∉ ⋃ i ∈ P.support, {v : ValuationSubring K | P.coeff i ∉ v})
    {x : HE.Cl K} (hx : x ∈ w) : aeval x P ∈ w := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (ValuationSubring.mem_comap.mp (coeff_mem' hP i)) (pow_mem hx i)

end InertiaFixesOffFinite

end G
end PadicSections
