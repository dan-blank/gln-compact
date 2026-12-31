import ForMathlib.Arithmetic.ExceptionalPrimes
import ForMathlib.Field.Automorphism.Complex
import ForMathlib.Valuation.AbsoluteValue.Basic
import ForMathlib.NumberField.Approximation.IntegralScaling
import ForMathlib.NumberField.Place.ValuationRing
later_mathlib

open Module Real IsDedekindDomain

namespace AbsoluteValue

variable {K Ω : Type*} [Field K] [Field Ω] {v w : AbsoluteValue Ω ℝ} {p : ℕ}

structure IsPadic (w : AbsoluteValue Ω ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  isNonarchimedean : IsNonarchimedean w
  apply_prime : w p = (p : ℝ)⁻¹

namespace IsPadic

theorem apply_prime_lt_one (hw : w.IsPadic p) : w p < 1 := by
  rw [hw.apply_prime]
  exact inv_lt_one_of_one_lt₀ (mod_cast hw.prime.one_lt)

theorem comp (hw : w.IsPadic p) (φ : K →+* Ω) : (w.comp φ.injective).IsPadic p where
  prime := hw.prime
  isNonarchimedean := hw.isNonarchimedean.absoluteValue_comp φ
  apply_prime := (congrArg w (map_natCast φ p)).trans hw.apply_prime

end IsPadic

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]

def Place.IsBelow (w : Place K) (v : AbsoluteValue Ω ℝ) : Prop :=
  ∀ x : K, v (algebraMap K Ω x) = w.abs x

theorem Place.IsBelow.under {k : Type*} [Field k] [NumberField k] [Algebra k K] [Algebra k Ω]
    [IsScalarTower k K Ω] {w : Place K} {v : AbsoluteValue Ω ℝ} (h : w.IsBelow v) :
    (w.under k).IsBelow v := fun x ↦ by
  rw [IsScalarTower.algebraMap_apply k K Ω, h, Place.abs_algebraMap]

namespace Place.IsBelow

variable {l : HeightOneSpectrum (𝓞 K)} {v : AbsoluteValue Ω ℝ} (h : (Place.finite l).IsBelow v)
include h

theorem isPadic : v.IsPadic l.residueChar := by
  have apply_natCast (n : ℕ) : v n = (Place.finite l).abs n := by
    rw [← map_natCast (algebraMap K Ω), h]
  have le_one (n : ℕ) : v n ≤ 1 := by simpa [apply_natCast] using (Place.finite l).abs_natCast_le n
  let := v.toNormedField
  have : IsUltrametricDist Ω := isUltrametricDist_iff_forall_norm_natCast_le_one.mpr le_one
  exact
    { prime := l.residueChar_prime
      isNonarchimedean := IsUltrametricDist.isNonarchimedean_norm
      apply_prime := by rw [apply_natCast, abs_finite_residueChar] }

theorem isNonarchimedean : IsNonarchimedean v := h.isPadic.isNonarchimedean

theorem apply_le_one_iff_valuation_le_one {x : K} :
    v (algebraMap K Ω x) ≤ 1 ↔ l.valuation K x ≤ 1 := by
  rw [h, abs_finite_le_one_iff]

theorem comap_valuationSubring : (v.valuationSubring h.isNonarchimedean).comap (algebraMap K Ω) =
    (l.valuation K).valuationSubring :=
  ValuationSubring.ext _ _ fun _ ↦ h.apply_le_one_iff_valuation_le_one

end Place.IsBelow

end NumberField
