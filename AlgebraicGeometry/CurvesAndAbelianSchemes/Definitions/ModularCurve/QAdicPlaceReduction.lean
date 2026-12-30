import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.QAdicPlace
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.ModularCurve.JExpansionLeadingCoefficient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.ModularCurve.JExpansionPowerOrder

set_option autoImplicit false

noncomputable section

open HahnSeries AlgebraicCurve

set_option synthInstance.maxHeartbeats 400000

namespace ModularCurve

variable (K : Type*) [Field K]

section JExpansionOrder

theorem jExpansionOverField_ne_zero_def : jExpansionOverField K ≠ 0 := by
  intro h
  have h1 : (jExpansionOverField K).coeff (-1 : ℤ) = 1 := coeff_jExpansionOverField_neg_one K
  rw [h, HahnSeries.coeff_zero] at h1
  exact zero_ne_one h1

theorem order_jExpansionOverField_def : (jExpansionOverField K).order = -1 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) ?_
  · rw [coeff_jExpansionOverField_neg_one]
    exact one_ne_zero
  · by_contra hlt
    rw [not_le] at hlt
    refine HahnSeries.coeff_order_eq_zero.not.mpr (jExpansionOverField_ne_zero_def K) ?_
    have h := coeff_jExpansionOverField_pow_of_lt K (b := 1) (m := (jExpansionOverField K).order)
      (by simpa using hlt)
    simpa using h

end JExpansionOrder

section QAdicPlaceMod

variable (F : IntermediateField K (LaurentSeries K))

variable {F} in

def jInvariantElement (hF : jExpansionOverField K ∈ F) : F := ⟨jExpansionOverField K, hF⟩

variable {F} in
@[simp]
theorem qSeriesBar_jInvariantElement (hF : jExpansionOverField K ∈ F) :
    qSeriesBar K F (jInvariantElement K hF) = jExpansionOverField K := rfl

variable {F} in
theorem jInvariantElement_ne_zero (hF : jExpansionOverField K ∈ F) : jInvariantElement K hF ≠ 0 := by
  intro h
  exact jExpansionOverField_ne_zero_def K (by simpa [jInvariantElement, Subtype.ext_iff] using h)

variable {F} in

theorem jInvariantElement_notMem_qIntegersBar (hF : jExpansionOverField K ∈ F) :
    jInvariantElement K hF ∉ qIntegersBar K F := by
  rw [mem_qIntegersBar_iff, qSeriesBar_jInvariantElement, order_jExpansionOverField_def]
  omega

variable {F} in
theorem qIntegersBar_ne_top_of_jExpansionOverField_mem (hF : jExpansionOverField K ∈ F) : qIntegersBar K F ≠ ⊤ := by
  intro h
  exact jInvariantElement_notMem_qIntegersBar K hF (h ▸ ValuationSubring.mem_top _)

variable {F} in

def jInvariantInvElement (hF : jExpansionOverField K ∈ F) : F := (jInvariantElement K hF)⁻¹

variable {F} in
theorem qSeriesBar_jInvariantInvElement (hF : jExpansionOverField K ∈ F) :
    qSeriesBar K F (jInvariantInvElement K hF) = (jExpansionOverField K)⁻¹ := by
  rw [jInvariantInvElement, qSeriesBar_inv, qSeriesBar_jInvariantElement]

variable {F} in
theorem jInvariantInvElement_ne_zero (hF : jExpansionOverField K ∈ F) : jInvariantInvElement K hF ≠ 0 :=
  inv_ne_zero (jInvariantElement_ne_zero K hF)

variable {F} in

theorem order_jInvariantInvElement (hF : jExpansionOverField K ∈ F) :
    (qSeriesBar K F (jInvariantInvElement K hF)).order = 1 := by
  rw [qSeriesBar_jInvariantInvElement, order_inv_of_ne_zero_bar (jExpansionOverField_ne_zero_def K), order_jExpansionOverField_def]
  omega

variable {F} in
theorem jInvariantInvElement_mem_qIntegersBar (hF : jExpansionOverField K ∈ F) :
    jInvariantInvElement K hF ∈ qIntegersBar K F := by
  rw [mem_qIntegersBar_iff, order_jInvariantInvElement]
  omega

variable {F} in

def uniformizerMod (hF : jExpansionOverField K ∈ F) : qIntegersBar K F :=
  ⟨jInvariantInvElement K hF, jInvariantInvElement_mem_qIntegersBar K hF⟩

variable {F} in
@[simp]
theorem coe_uniformizerMod (hF : jExpansionOverField K ∈ F) :
    ((uniformizerMod K hF : qIntegersBar K F) : F) = jInvariantInvElement K hF := rfl

variable {F} in
theorem uniformizerMod_ne_zero (hF : jExpansionOverField K ∈ F) :
    ((uniformizerMod K hF : qIntegersBar K F) : F) ≠ 0 :=
  jInvariantInvElement_ne_zero K hF

variable {F} in

theorem irreducible_uniformizerMod (hF : jExpansionOverField K ∈ F) :
    Irreducible (uniformizerMod K hF) := by
  constructor
  · rw [isUnit_qIntegersBar_iff (uniformizerMod_ne_zero K hF), coe_uniformizerMod,
      order_jInvariantInvElement]
    omega
  · rintro a b hab
    have hab' : jInvariantInvElement K hF = (a : F) * (b : F) := by
      have := congrArg (fun z : qIntegersBar K F => (z : F)) hab
      simpa using this
    have ha0 : (a : F) ≠ 0 := by
      intro h
      exact jInvariantInvElement_ne_zero K hF (by rw [hab', h, zero_mul])
    have hb0 : (b : F) ≠ 0 := by
      intro h
      exact jInvariantInvElement_ne_zero K hF (by rw [hab', h, mul_zero])
    have hsum : (qSeriesBar K F (a : F)).order + (qSeriesBar K F (b : F)).order = 1 := by
      rw [← order_qSeriesBar_mul ha0 hb0, ← hab', order_jInvariantInvElement]
    have ha' : (0 : ℤ) ≤ (qSeriesBar K F (a : F)).order := a.2
    have hb' : (0 : ℤ) ≤ (qSeriesBar K F (b : F)).order := b.2
    rcases eq_or_lt_of_le ha' with ha0' | hapos
    · exact Or.inl ((isUnit_qIntegersBar_iff ha0).mpr ha0'.symm)
    rcases eq_or_lt_of_le hb' with hb0' | hbpos
    · exact Or.inr ((isUnit_qIntegersBar_iff hb0).mpr hb0'.symm)
    omega

variable {F} in

theorem qIntegersBar_isPrincipalIdealRing_of_jExpansionOverField_mem (hF : jExpansionOverField K ∈ F) :
    IsPrincipalIdealRing (qIntegersBar K F) := by
  refine (IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨uniformizerMod K hF, irreducible_uniformizerMod K hF, ?_⟩).toIsPrincipalIdealRing
  rintro x hx
  have hf : (x : F) ≠ 0 := fun h => hx (Subtype.ext h)
  have hmnonneg : (0 : ℤ) ≤ (qSeriesBar K F (x : F)).order := x.2
  set n : ℕ := (qSeriesBar K F (x : F)).order.toNat with hn
  have hmn : (n : ℤ) = (qSeriesBar K F (x : F)).order := Int.toNat_of_nonneg hmnonneg
  refine ⟨n, ?_⟩
  have hπn : (jInvariantInvElement K hF) ^ n ≠ 0 := pow_ne_zero _ (jInvariantInvElement_ne_zero K hF)
  have hdiv0 : (x : F) / (jInvariantInvElement K hF) ^ n ≠ 0 := div_ne_zero hf hπn
  have hπorder : (qSeriesBar K F ((jInvariantInvElement K hF) ^ n)).order = n := by
    rw [qSeriesBar_pow, order_pow_of_ne_zero_bar (qSeriesBar_ne_zero (jInvariantInvElement_ne_zero K hF)),
      order_jInvariantInvElement, mul_one]
  have hu0 : (qSeriesBar K F ((x : F) / (jInvariantInvElement K hF) ^ n)).order = 0 := by
    rw [div_eq_mul_inv, order_qSeriesBar_mul hf (inv_ne_zero hπn), qSeriesBar_inv,
      order_inv_of_ne_zero_bar (qSeriesBar_ne_zero hπn), hπorder, ← hmn]
    ring
  have humem : (x : F) / (jInvariantInvElement K hF) ^ n ∈ qIntegersBar K F := by
    rw [mem_qIntegersBar_iff, hu0]
  have hu : IsUnit (⟨(x : F) / (jInvariantInvElement K hF) ^ n, humem⟩ : qIntegersBar K F) :=
    (isUnit_qIntegersBar_iff hdiv0).mpr hu0
  refine ⟨hu.unit, ?_⟩
  refine Subtype.ext ?_
  have hcoe : ((hu.unit : qIntegersBar K F) : F) = (x : F) / (jInvariantInvElement K hF) ^ n := by
    rw [IsUnit.unit_spec]
  push_cast
  rw [hcoe, mul_comm, coe_uniformizerMod, div_mul_cancel₀]
  exact hπn

variable {F} in

def qInftyPlaceMod (hF : jExpansionOverField K ∈ F) : Place K F where
  toValuationSubring := qIntegersBar K F
  algebraMap_mem' := fun a => by
    rw [mem_qIntegersBar_iff, qSeriesBar_algebraMap]
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [HahnSeries.single_eq_zero, HahnSeries.order_zero, le_refl]
    · rw [HahnSeries.order_single ha]
  ne_top' := qIntegersBar_ne_top_of_jExpansionOverField_mem K hF
  isPrincipalIdealRing' := qIntegersBar_isPrincipalIdealRing_of_jExpansionOverField_mem K hF

variable {F} in
@[simp]
theorem qInftyPlaceMod_toValuationSubring (hF : jExpansionOverField K ∈ F) :
    (qInftyPlaceMod K hF).toValuationSubring = qIntegersBar K F := rfl

end QAdicPlaceMod

end ModularCurve
