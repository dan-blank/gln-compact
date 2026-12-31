import ForMathlib.Derivation.Basic
import ForMathlib.Field.Transcendence.AlgebraicIndependent
import ForMathlib.Valuation.Gauss.Norm
later_mathlib

open MvPolynomial IsLocalRing IntermediateField

namespace Valuation

variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}

variable (K) in
structure IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)

theorem IsGaussFamily.of_isEquiv (h : v.IsGaussFamily K T) {Γ' : Type*}
    [LinearOrderedCommGroupWithZero Γ']
    {v' : Valuation L Γ'} (equiv : v.IsEquiv v') : v'.IsGaussFamily K T :=
  ⟨fun i ↦ equiv.le_one_iff_le_one.1 (h.le_one i), fun P d ↦ (equiv _ _).1 (h.coeff_le P d)⟩

theorem IsGaussFamily.comp (h : v.IsGaussFamily K T) {f : τ → ι} (hf : f.Injective) :
    v.IsGaussFamily K (T ∘ f) where
  le_one _ := h.le_one _
  coeff_le P d := by
    simpa [aeval_rename, coeff_rename_mapDomain f hf] using h.coeff_le (rename f P) (d.mapDomain f)

theorem IsGaussFamily.comap {K' L' : Type*} [Field K'] [Field L'] [Algebra K' L'] {a : K →+* K'}
    {j : L →+* L'} (hj : j.comp (algebraMap K L) = (algebraMap K' L').comp a) {v' : Valuation L' Γ}
    (h : v'.IsGaussFamily K' (j ∘ T)) : (v'.comap j).IsGaussFamily K T where
  le_one := h.le_one
  coeff_le P d := by
    have constant (c : K) : j (algebraMap K L c) = algebraMap K' L' (a c) := RingHom.congr_fun hj c
    have aeval_eq : j (aeval T P) = aeval (j ∘ T) (P.map a) := by
      simp only [aeval_def, eval₂_comp_left, eval₂_map, hj]
    simpa only [comap_apply, aeval_eq, constant, coeff_map] using h.coeff_le (P.map a) d

namespace IsGaussFamily

variable (h : v.IsGaussFamily K T)
include h

theorem valuation_aeval (P : MvPolynomial ι K) :
    v (aeval T P) = (v.comap (algebraMap K L)).gauss P :=
  le_antisymm (v.map_aeval_le ((v.comap (algebraMap K L)).coeff_le_gauss P) h.le_one)
    ((gauss_le_iff _).2 (h.coeff_le P))

theorem exists_valuation_aeval_eq_valuation_coeff (P : MvPolynomial ι K) :
    ∃ d, v (aeval T P) = v (algebraMap K L (P.coeff d)) :=
  (isGreatest_gauss _ P).1.imp fun _ eq ↦ (h.valuation_aeval P).trans eq.symm

theorem exists_valuation_eq_valuation_algebraMap {x : L} (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  choose d hd using h.exists_valuation_aeval_eq_valuation_coeff
  exact ⟨P.coeff (d P) / Q.coeff (d Q), by simp [hd]⟩

variable {R : Type*} [CommRing R] [Algebra R L] {δ : Derivation R L L} {x : L}

end IsGaussFamily

theorem exists_comap_eq_of_isFractionRing {R Γ : Type*} [CommRing R] [IsDomain R]
    [LinearOrderedCommGroupWithZero Γ] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (u : Valuation R Γ) (hu : u.supp = ⊥) : ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩

theorem _root_.AlgebraicIndependent.exists_valuationSubring_weightedGauss
    (hT : AlgebraicIndependent K T) (u : Valuation K Γ) {w : ι → Γ} (hw : ∀ i, w i ≠ 0) :
    ∃ O : ValuationSubring L, ∀ P Q : MvPolynomial ι K,
      O.valuation (aeval T P) ≤ O.valuation (aeval T Q) ↔
        u.weightedGauss w P ≤ u.weightedGauss w Q := by
  let A := MvPolynomial ι K
  let F := FractionRing A
  obtain ⟨u', hu'⟩ : ∃ u' : Valuation F Γ, u'.comap (algebraMap A F) = u.weightedGauss w :=
    exists_comap_eq_of_isFractionRing F _ (u.supp_weightedGauss hw)
  let : Algebra A L := (aeval T : A →ₐ[K] L).toAlgebra
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective ..).2 hT
  let : Algebra F L := FractionRing.liftAlgebra A L
  obtain ⟨O, equiv⟩ := u'.exists_isEquiv_comap L
  refine ⟨O, fun P Q ↦ ?_⟩
  simpa only [← hu', comap_apply, ← IsScalarTower.algebraMap_apply] using!
    equiv.symm (algebraMap A F P) (algebraMap A F Q)

theorem _root_.ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.comap (algebraMap K L) = O ∧ U.valuation.IsGaussFamily K T := by
  obtain ⟨U, hU⟩ : ∃ U : ValuationSubring L, ∀ P Q : MvPolynomial ι K,
      U.valuation (aeval T P) ≤ U.valuation (aeval T Q) ↔
        O.valuation.gauss P ≤ O.valuation.gauss Q :=
    hT.exists_valuationSubring_weightedGauss O.valuation fun _ ↦ one_ne_zero
  refine ⟨U, ?_, fun i ↦ by simpa using hU (X i) 1, fun P d ↦ ?_⟩
  · ext c
    simpa [ValuationSubring.valuation_le_one_iff] using hU (C c) 1
  · simpa [coeff_le_gauss] using hU (C (P.coeff d)) P

instance hasExtension_comap (v : Valuation L Γ) : (v.comap (algebraMap K L)).HasExtension v :=
  ⟨.refl⟩

local instance instFaithfulSMul_forMathlib {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}

variable (K) in
theorem IsGaussFamily.restrictScalars (h : v.IsGaussFamily E T) : v.IsGaussFamily K T :=
  IsGaussFamily.comap (j := .id L) (IsScalarTower.algebraMap_eq K E L) h

instance instHasExtensionComapAlgebraMap : (v.comap (algebraMap K L)).HasExtension (v.comap (algebraMap E L)) :=
  ⟨IsScalarTower.algebraMap_eq K E L ▸ .refl⟩

instance instIsScalarTowerSubtypeMemValuationSubringValuationSubringComapAlgebraMap : IsScalarTower (v.comap (algebraMap K L)).valuationSubring
    (v.comap (algebraMap E L)).valuationSubring
    v.valuationSubring :=
  .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K E L c)

end Valuation
