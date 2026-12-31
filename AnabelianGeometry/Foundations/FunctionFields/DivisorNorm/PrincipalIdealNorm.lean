import Mathlib

namespace PadicSections
namespace H

open IsDedekindDomain IsLocalRing

section

variable {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing R] [IsDedekindDomain R] [Algebra O R] [Module.Finite O R]
  [Module.IsTorsionFree O R]

noncomputable def LNormC_c (v : HeightOneSpectrum R) (x : R) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors

theorem LNormC_liesOver (v : HeightOneSpectrum R) : v.asIdeal.LiesOver (maximalIdeal O) := by
  have := v.isMaximal
  have : (v.asIdeal.under O).IsMaximal := inferInstance
  exact ⟨(IsLocalRing.eq_maximalIdeal this).symm⟩

theorem LNormC_supp {x : R} (hx : x ≠ 0) :
    ∀ v : HeightOneSpectrum R, LNormC_c v x ≠ 0 →
      v ∈ (Ideal.finite_factors (I := Ideal.span {x})
        (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])).toFinset := by
  intro v hv
  have hI : Ideal.span {x} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  rw [Set.Finite.mem_toFinset]
  exact (Associates.count_ne_zero_iff_dvd hI v.irreducible).1 hv

variable [PerfectField (FractionRing O)]

end

end H
end PadicSections
