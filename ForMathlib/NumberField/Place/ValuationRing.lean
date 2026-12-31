import ForMathlib.Valuation.AbsoluteValue.Real
import ForMathlib.Valuation.Place.Conjugate
import ForMathlib.Valuation.Extension.Basic
import ForMathlib.Valuation.Congruence
import ForMathlib.NumberField.Galois.ConjugatePrimes
import ForMathlib.NumberField.Place.Average
import ForMathlib.Compatibility02.LemmasPart02
later_mathlib

open Module Function Real IsDedekindDomain NumberField

open IntermediateField in
theorem NumberField.exists_isGalois_mem {L : Type*} [Field L] [NumberField L]
    (s : AlgebraicClosure L) :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M), IsGalois ℚ M ∧ s ∈ M := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := L) s)
  have := Module.Finite.trans (R := ℚ) L L⟮s⟯
  have := IsAlgClosure.ofAlgebraic ℚ L (AlgebraicClosure L)
  let N := normalClosure ℚ L⟮s⟯ (AlgebraicClosure L)
  have le : L⟮s⟯.restrictScalars ℚ ≤ N := le_normalClosure _
  exact ⟨N.toSubfield.toIntermediateField fun x => le (L⟮s⟯.algebraMap_mem x),
    .of_module_finite ℚ N, (IsGalois.normalClosure ℚ _ _ : IsGalois ℚ N), le (mem_adjoin_simple_self L s)⟩

theorem NumberField.exists_isGalois_isSquare (K : Type) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N),
      IsGalois ℚ N ∧ Fact (IsSquare (-1 : N)) ∧ Nonempty (K →+* N) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
  obtain ⟨N, _, galois, mem⟩ := exists_isGalois_mem i
  exact ⟨N, _, ‹_›, galois, ⟨⟨i, mem⟩, Subtype.ext hi⟩, ⟨algebraMap K N⟩⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace IsDedekindDomain.HeightOneSpectrum

section ValuationSubring

instance finite_residueField_valuationSubring (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.valuation K).valuationSubring) := by
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  exact .of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal (v.valuationSubringAtPrime K)).toEquiv

theorem _root_.ValuationSubring.exists_heightOneSpectrum_eq_of_ne_top {O : ValuationSubring K}
    (hO : O ≠ ⊤) :
    ∃ v : HeightOneSpectrum (𝓞 K), O = (v.valuation K).valuationSubring :=
  O.exists_eq_valuationSubring_adic hO fun a ↦
    O.mem_of_valuation_le_one _ (O.valuation.le_one_of_isIntegral a.isIntegral_coe)

variable {Ω : Type*} [Field Ω] (v : HeightOneSpectrum (𝓞 K))

theorem exists_valuationSubring_comap_eq (ι : K →+* Ω) :
    ∃ O : ValuationSubring Ω, O.comap ι = (v.valuation K).valuationSubring :=
  letI := ι.toAlgebra
  (v.valuation K).valuationSubring.exists_comap_eq

variable {v} {ι : K →+* Ω} {O : ValuationSubring Ω}

theorem isEquiv_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring) :
    (O.valuation.comap ι).IsEquiv (v.valuation K) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ← hO]
  ext x
  exact O.valuation_le_one_iff (ι x)

theorem valuation_le_iff_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring)
    {x y : K} : O.valuation (ι x) ≤ O.valuation (ι y) ↔ v.valuation K x ≤ v.valuation K y :=
  (isEquiv_of_comap_eq hO).le_iff_le

theorem mem_iff_valuation_le_one_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring)
    {x : K} :
    ι x ∈ O ↔ v.valuation K x ≤ 1 := by
  rw [← ValuationSubring.mem_comap, hO, Valuation.mem_valuationSubring_iff]

theorem valuation_eq_one_iff_of_comap_eq (hO : O.comap ι = (v.valuation K).valuationSubring)
    {x : K} : O.valuation (ι x) = 1 ↔ v.valuation K x = 1 :=
  (isEquiv_of_comap_eq hO).eq_one_iff_eq_one

theorem comap_valuationSubring [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    (w.valuation L).valuationSubring.comap (algebraMap K L) =
      ((w.under (𝓞 K)).valuation K).valuationSubring := by
  ext x
  simpa using w.valuation_algebraMap_le_iff x 1

end ValuationSubring

theorem card_inertia [Algebra K L] [IsGalois K L] (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under (𝓞 K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]

theorem ramificationIdx_dvd_finrank [Algebra K L] [IsGalois K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.ramificationIdx (𝓞 K) ∣ finrank K L := by
  rw [← card_inertia, ← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_subgroup_dvd_card _

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

open NumberField
open scoped NNReal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (w : HeightOneSpectrum (𝓞 K))

noncomputable def realValuation : Valuation K ℝ≥0 :=
  (Place.finite w).abs.toValuation (Place.isNonarchimedean_abs_finite w)

@[simp] theorem coe_realValuation (x : K) : w.realValuation x = (Place.finite w).abs x := rfl

theorem realValuation_lt_one_iff_mem {a : 𝓞 K} : w.realValuation a < 1 ↔ a ∈ w.asIdeal :=
  (Place.abs_finite_lt_one_iff w).trans (w.valuation_lt_one_iff_mem a)

theorem realValuation_residueChar_lt_one : w.realValuation w.residueChar < 1 := by
  simpa using w.realValuation_lt_one_iff_mem.2 (w.natCast_mem_iff.2 dvd_rfl)

instance : w.realValuation.IsNontrivial where
  exists_val_nontrivial := ⟨w.residueChar, by simp [w.residueChar_prime.ne_zero],
    w.realValuation_residueChar_lt_one.ne⟩

end IsDedekindDomain.HeightOneSpectrum
