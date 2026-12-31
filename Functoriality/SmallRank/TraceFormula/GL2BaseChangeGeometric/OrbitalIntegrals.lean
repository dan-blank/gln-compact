import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.RegularOrbitalIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem rationalCharValue_unit (χ : IdeleGroup₃ K →* ℂˣ) (u : Kˣ) : rv1 χ u.val = χ (principalIdele₂ K u) := by
  rw [rv1, dif_neg u.ne_zero]; congr 3; exact Units.ext rfl
theorem rationalCharValue_zero (χ : IdeleGroup₃ K →* ℂˣ) : rv1 χ 0 = 0 := by simp [rv1]
theorem rationalCharValue_mul₂ (χ : IdeleGroup₃ K →* ℂˣ) (a b : K) : rv1 χ (a * b) = rv1 χ a * rv1 χ b := by
  by_cases ha : a = 0
  · simp [ha, rationalCharValue_zero]
  by_cases hb : b = 0
  · simp [hb, rationalCharValue_zero]
  have := rationalCharValue_unit χ (Units.mk0 a ha * Units.mk0 b hb)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← rationalCharValue_unit, ← rationalCharValue_unit] at this
  simpa using this
theorem rationalCharValue_norm_le_one {χ : IdeleGroup₃ K →* ℂˣ} (h : ∀ a, ‖(χ a : ℂ)‖ = 1) (a : K) : ‖rv1 χ a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha, rationalCharValue_zero]
  · rw [rv1, dif_neg ha, h]
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (x y : G K j) : C.mu (x * y) = C.mu x * C.mu y := by
  simp only [UnitaryIdeleCharacterPair.mu, adelicDet_mul, map_mul, Units.val_mul, mul_div_mul_comm]
theorem mu_norm (C : UnitaryIdeleCharacterPair K) (x : G K j) : ‖C.mu x‖ = 1 := by
  rw [UnitaryIdeleCharacterPair.mu, norm_div, C.u₁, C.u₂]; simp
theorem mu_ne (C : UnitaryIdeleCharacterPair K) (x : G K j) : C.mu x ≠ 0 := fun h => by
  have := mu_norm C x; rw [h] at this; simp at this
theorem mu_cont (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K j → ℂ) :=
  (Units.continuous_val.comp (C.c₁.comp continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)) fun x => Units.ne_zero _
theorem toA_eq (p : X K j) : toA p = fX (φK K) p := rfl
theorem toA_act (x : GL (Fin j) K) (p : X K j) : toA (act x p) = act (jG (rationalToAdelicGL₄ K _ x)) (toA p) := by
  rw [toA_eq, fX_act_eq_act_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; rfl
def Fn (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) j → ℂ) (P : X (AdeleRingProduct K) j) (x : G K j) : ℂ := Φ (act (jG x) P) * C.mu x
theorem act_cont (P : X (AdeleRingProduct K) j) : Continuous fun x : G K j => act (jG x) P := by
  have c0 : Continuous fun x : G K j => adelicMatrixHom₂ x := LocalHarmonicAnalysis.FlathNumberField.continuous_vG
  have c1 : Continuous fun x : G K j => adelicMatrixHom₂ x⁻¹ := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_inv
  have e : (fun x : G K j => act (jG x) P) = fun x => mk (adelicMatrixHom₂ x⁻¹ * mt P * adelicMatrixHom₂ x) (rw P ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ cl P) := by
    funext x
    have : ((jG x)⁻¹).val = adelicMatrixHom₂ x⁻¹ := by rw [← map_inv]; rfl
    rw [act, this]; rfl
  rw [e]
  refine continuous_pi ?_
  rintro (⟨a, b⟩ | a | a)
  · exact ((c1.matrix_mul continuous_const).matrix_mul c0).matrix_elem a b
  · exact (continuous_apply a).comp (continuous_const.matrix_vecMul c0)
  · exact (continuous_apply a).comp (c1.matrix_mulVec continuous_const)
theorem Fn_cont (C : UnitaryIdeleCharacterPair K) {Φ : X (AdeleRingProduct K) j → ℂ} (h : Continuous Φ) (P) : Continuous (Fn C Φ P) :=
  (h.comp (act_cont P)).mul (mu_cont C)
theorem Fn_shift (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) j → ℂ) (P) (r y : G K j) :
    Fn C Φ (act (jG r) P) y = Fn C Φ P (r * y) * (C.mu r)⁻¹ := by
  simp only [Fn, act_act, map_mul, mu_mul]
  field_simp [mu_ne C r]
theorem int_shift (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) j → ℂ) (P) (r : G K j) (μ : Measure (G K j)) [μ.IsHaarMeasure] :
    ∫ y, Fn C Φ (act (jG r) P) y ∂μ = (∫ y, Fn C Φ P y ∂μ) * (C.mu r)⁻¹ := by
  simp only [Fn_shift]
  rw [integral_mul_const, integral_mul_left_eq_self (Fn C Φ P) r]
theorem Psi_eq (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (Φ) (p : X K j) :
    Psi C μ Φ p = rv1 C.χ₁ (D1 p) * rv1 C.χ₂ (D2 p) * ∫ x, Fn C Φ (toA p) x ∂μ := rfl
theorem Psi_act (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) [μ.IsHaarMeasure] (Φ) (x : GL (Fin j) K) (p : X K j) :
    Psi C μ Φ (act x p) = Psi C μ Φ p := by
  let T : Kˣ := GeneralLinearGroup.det x
  have hT : x.val.det = T.val := rfl
  have hT' : (x⁻¹).val.det = (T⁻¹).val := by
    show (GeneralLinearGroup.det x⁻¹).val = _
    rw [map_inv]
  have hm : C.mu (rationalToAdelicGL₄ K _ x) = (C.χ₁ (principalIdele₂ K T) : ℂ) / C.χ₂ (principalIdele₂ K T) := by rw [UnitaryIdeleCharacterPair.mu, adelicDet_rational]
  rw [Psi_eq, Psi_eq, toA_act, int_shift, D1_act, D2_act, rationalCharValue_mul₂, rationalCharValue_mul₂, hT, hT', rationalCharValue_unit, rationalCharValue_unit, hm, map_inv, map_inv, Units.val_inv_eq_inv_val]
  have h1 : (C.χ₁ (principalIdele₂ K T) : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (C.χ₂ (principalIdele₂ K T) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
theorem out_rel (p : {p : X K j // Reg p}) : ∃ x, act x (Quotient.out (Quotient.mk (orb K j) p)).1 = p.1 :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orb K j) p))
theorem Psi_zero (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) {Φ} (hN : HasRegularSupport Φ) {p : X K j} (h : d1 p = 0 ∨ d2 p = 0) : Psi C μ Φ p = 0 := by
  have : ∀ x, Fn C Φ (toA p) x = 0 := fun x => by
    rw [Fn]
    by_cases h0 : Φ (act (jG x) (toA p)) = 0
    · rw [h0, zero_mul]
    · exfalso
      obtain ⟨e1, e2⟩ := hN _ h0
      rw [d1_act, toA_eq, d1_mapPoint] at e1
      rw [d2_act, toA_eq, d2_mapPoint] at e2
      rcases h with h | h
      · rw [h, map_zero] at e1; exact e1 rfl
      · rw [h, map_zero] at e2; exact e2 rfl
  rw [Psi_eq]; simp [this]
end CyclicBaseChange.E.RegularOrbitalIntegrals
end
end
