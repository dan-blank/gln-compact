import Mathlib

open NumberField IsDedekindDomain Filter Polynomial

noncomputable section

namespace ReciprocityAllWeights.Euler

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem eventually_above {P : HeightOneSpectrum (𝓞 K) → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ P w := by
  have unramified : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
    exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
  refine ((eventually_cofinite.1 (unramified.and h)).image fun w => w.under (𝓞 F)).eventually_cofinite_notMem.mono fun v out w e => ?_
  by_contra no
  exact out ⟨w, no, e⟩

end ReciprocityAllWeights.Euler
