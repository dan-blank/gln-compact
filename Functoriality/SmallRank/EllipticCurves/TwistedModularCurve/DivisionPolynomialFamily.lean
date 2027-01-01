import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Functoriality.SmallRank.Curves.MoretBailly.LocalFields
import Functoriality.SmallRank.EllipticCurves.TateModule.GoodReduction
import Functoriality.SmallRank.NumberFields.SUnits.Hermite
section
open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.GoodReductionValuationRing
noncomputable section
namespace TotallyRealModularity.P.U
variable {O O' : ValuationSubring Qb} {P : Ideal Zb}

theorem valuationSubring_eq_of_centered (hP : P.IsMaximal) (h : IsValuationRingOf O P) (h' : IsValuationRingOf O' P) : O' = O := by
  ext x; rw [frac hP h', frac hP h]

theorem val_mono (hP : P.IsMaximal) (h : IsValuationRingOf O P) {g : G} (hg : g ∈ Dec P) {a b : Qb}
    (e : O.valuation a ≤ O.valuation b) : O.valuation (g a) ≤ O.valuation (g b) := by
  have gm : ∀ x, x ∈ O → g x ∈ O := fun x hx => (smul_mem_valuationSubring_iff hP h (by rwa [mem_Dec.1 hg])).2 hx
  by_cases b0 : b = 0
  · have : a = 0 := by
      subst b0
      simpa using e
    simp [this, b0]
  have gb : g b ≠ 0 := by simpa using b0
  have : a / b ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ e zero_le
  have := gm _ this
  rw [map_div₀, ← O.valuation_le_one_iff, map_div₀] at this
  have v0 : O.valuation (g b) ≠ 0 := by simpa using gb
  exact (div_le_one₀ (zero_lt_iff.2 v0)).1 this

theorem not_sq (k : Type) [Field k] [NumberField k] (q : Ideal (𝓞 k)) [q.IsPrime] [Algebra.IsUnramifiedAt ℤ q]
    {l : ℕ} (hl : l.Prime) (lq : (l : 𝓞 k) ∈ q) : (l : 𝓞 k) ∉ q ^ 2 := fun c => by
  have l0 : ((l : ℤ)) ≠ 0 := by exact_mod_cast hl.ne_zero
  have e1 : q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one q ℤ
  have ml : (Ideal.span {(l : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
  have hu : Ideal.span {(l : ℤ)} = q.under ℤ := by
    refine ml.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using lq
  have : q.LiesOver (Ideal.span {(l : ℤ)}) := ⟨hu⟩
  have mp : (Ideal.span {(l : ℤ)}).map (algebraMap ℤ (𝓞 k)) ≠ ⊥ := by
    rw [Ne, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot]
    simpa using hl.ne_zero
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' (p := Ideal.span {(l : ℤ)}) (q := q) mp] at e1
  have hle : (Ideal.span {(l : ℤ)}).map (algebraMap ℤ (𝓞 k)) ≤ q := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using lq
  refine (Ideal.ramificationIdx'_ne_one_iff hle).2 ?_ e1
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa using c

end TotallyRealModularity.P.U
end
end
