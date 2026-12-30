import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.StandardMeasureDataCompact
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.ArithmeticCuspRealization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.SiegelCovering

set_option autoImplicit false

open IsDedekindDomain NumberField MeasureTheory Matrix
open NumberField.AdelicHaar NumberField.AdelicLevel NumberField.AdelicBox
open AutomorphicForm AutomorphicForm.AdelicSiegelSet AutomorphicForm.SiegelCovering
open NumberField.SiegelVolume

noncomputable section

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

open scoped nonZeroDivisors in

noncomputable def finIdeleExponentAt (v : HeightOneSpectrum (𝓞 F))
    (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) : ℤ :=
  -WithZero.log (Valued.v ((δ : FiniteAdeleRing (𝓞 F) F) v))

private theorem valued_finIdele_ne_zero (v : HeightOneSpectrum (𝓞 F))
    (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    Valued.v ((δ : FiniteAdeleRing (𝓞 F) F) v) ≠ 0 := by
  rw [ne_eq, map_eq_zero]
  intro h
  have : ((δ * δ⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v = 1 := by
    rw [mul_inv_cancel, Units.val_one, coe_one_apply]
  rw [Units.val_mul, coe_mul_apply, h, zero_mul] at this
  exact zero_ne_one this

@[simp] theorem finIdeleExponentAt_one (v : HeightOneSpectrum (𝓞 F)) :
    finIdeleExponentAt F v 1 = 0 := by
  unfold finIdeleExponentAt
  rw [Units.val_one, coe_one_apply, map_one, WithZero.log_one, neg_zero]

theorem finIdeleExponentAt_mul (v : HeightOneSpectrum (𝓞 F))
    (δ₁ δ₂ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    finIdeleExponentAt F v (δ₁ * δ₂) = finIdeleExponentAt F v δ₁ + finIdeleExponentAt F v δ₂ := by
  unfold finIdeleExponentAt
  rw [Units.val_mul, coe_mul_apply, map_mul,
    WithZero.log_mul (valued_finIdele_ne_zero F v δ₁) (valued_finIdele_ne_zero F v δ₂), neg_add]

private theorem finite_support_finIdeleExponentAt (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    {v | finIdeleExponentAt F v δ ≠ 0}.Finite := by
  have hδ : ∀ᶠ v in Filter.cofinite, (δ : FiniteAdeleRing (𝓞 F) F) v
      ∈ v.adicCompletionIntegers F := (δ : FiniteAdeleRing (𝓞 F) F).2
  have hδi : ∀ᶠ v in Filter.cofinite, ((δ⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
      FiniteAdeleRing (𝓞 F) F) v ∈ v.adicCompletionIntegers F :=
    ((δ⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F).2
  refine Set.Finite.subset (Filter.eventually_cofinite.mp (hδ.and hδi)) ?_
  intro v hv hgood
  apply hv

  have hprod : Valued.v ((δ : FiniteAdeleRing (𝓞 F) F) v) *
      Valued.v (((δ⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v) = 1 := by
    rw [← map_mul, ← coe_mul_apply, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, coe_one_apply, map_one]
  have heq : Valued.v ((δ : FiniteAdeleRing (𝓞 F) F) v) = 1 :=
    le_antisymm hgood.1 (le_of_eq_of_le hprod.symm (mul_le_of_le_one_right' hgood.2))
  simp [finIdeleExponentAt, heq]

open scoped nonZeroDivisors in

noncomputable def finAssocFracIdeal (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    FractionalIdeal (𝓞 F)⁰ F :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F), (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ finIdeleExponentAt F v δ

open scoped nonZeroDivisors in
theorem finAssocFracIdeal_ne_zero (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    finAssocFracIdeal F δ ≠ 0 := by
  classical
  unfold finAssocFracIdeal
  rw [finprod_eq_prod_of_mulSupport_subset _
    (s := (finite_support_finIdeleExponentAt F δ).toFinset)
    (fun v hv => by
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      intro h
      exact hv (by simp only [h, zpow_zero]))]
  exact Finset.prod_ne_zero_iff.mpr fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

open scoped nonZeroDivisors in
theorem count_finAssocFracIdeal (v : HeightOneSpectrum (𝓞 F))
    (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    FractionalIdeal.count F v (finAssocFracIdeal F δ) = finIdeleExponentAt F v δ :=
  FractionalIdeal.count_finprod F v _ (Filter.eventually_cofinite.mpr
    (by simpa using finite_support_finIdeleExponentAt F δ))

open scoped nonZeroDivisors in
theorem finAssocFracIdeal_mul (δ₁ δ₂ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    finAssocFracIdeal F (δ₁ * δ₂) = finAssocFracIdeal F δ₁ * finAssocFracIdeal F δ₂ := by
  have h0 : finAssocFracIdeal F (δ₁ * δ₂) ≠ 0 := finAssocFracIdeal_ne_zero F _
  have h12 : finAssocFracIdeal F δ₁ * finAssocFracIdeal F δ₂ ≠ 0 :=
    mul_ne_zero (finAssocFracIdeal_ne_zero F _) (finAssocFracIdeal_ne_zero F _)
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (R := 𝓞 F) (K := F) h0,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (R := 𝓞 F) (K := F) h12]
  refine finprod_congr fun v => ?_
  rw [count_finAssocFracIdeal, finIdeleExponentAt_mul,
    FractionalIdeal.count_mul F v
      (finAssocFracIdeal_ne_zero F δ₁) (finAssocFracIdeal_ne_zero F δ₂),
    count_finAssocFracIdeal, count_finAssocFracIdeal]

open scoped nonZeroDivisors Classical in
theorem finIdeleExponentAt_localUnit_uniformizer (v w : HeightOneSpectrum (𝓞 F)) :
    finIdeleExponentAt F w (localUnit (𝓞 F) F v (uniformizerUnit F v)) =
      if w = v then 1 else 0 := by
  unfold finIdeleExponentAt
  by_cases hw : w = v
  · subst hw
    rw [ite_eq_left rfl, localUnit_apply_self, valued_uniformizerUnit, WithZero.log_exp]
    ring
  · rw [ite_eq_right hw, localUnit_apply_of_ne (𝓞 F) F v _ hw, map_one, WithZero.log_one, neg_zero]

open scoped nonZeroDivisors in

noncomputable def contentHomFin : (FiniteAdeleRing (𝓞 F) F)ˣ →* ClassGroup (𝓞 F) where
  toFun δ := ClassGroup.mk F (Units.mk0 (finAssocFracIdeal F δ) (finAssocFracIdeal_ne_zero F δ))
  map_one' := by
    rw [← map_one (ClassGroup.mk (R := 𝓞 F) (K := F))]
    congr 1
    refine Units.ext ?_
    simp only [Units.val_mk0, Units.val_one, finAssocFracIdeal]
    exact finprod_eq_one_of_forall_eq_one fun v => by rw [finIdeleExponentAt_one, zpow_zero]
  map_mul' δ₁ δ₂ := by
    rw [← map_mul]
    congr 1
    exact Units.ext (by simpa using finAssocFracIdeal_mul F δ₁ δ₂)

open scoped nonZeroDivisors in
theorem contentHomFin_apply (δ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    contentHomFin F δ =
      ClassGroup.mk F (Units.mk0 (finAssocFracIdeal F δ) (finAssocFracIdeal_ne_zero F δ)) := rfl

open scoped nonZeroDivisors Classical in

theorem contentHomFin_surjective : Function.Surjective (contentHomFin F) := by
  classical
  intro c
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective c
  have hI0 : ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero I)
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      FractionalIdeal.count F v ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors _)
  set s : Finset (HeightOneSpectrum (𝓞 F)) := hfin.toFinset with hs
  refine ⟨∏ v ∈ s, (localUnit (𝓞 F) F v (uniformizerUnit F v)) ^
      (FractionalIdeal.count F v ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)).toNat, ?_⟩
  show ClassGroup.mk F _ = c
  rw [← hI, ← ClassGroup.mk_mk0 F]
  refine congrArg (ClassGroup.mk F) (Units.ext ?_)
  show finAssocFracIdeal F _ = ((FractionalIdeal.mk0 F I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FractionalIdeal (𝓞 F)⁰ F)
  rw [FractionalIdeal.coe_mk0]
  conv_rhs =>
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (R := 𝓞 F) (K := F) hI0]
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (R := 𝓞 F) (K := F)
      (finAssocFracIdeal_ne_zero F _)]
  refine finprod_congr fun w => congrArg _ ?_
  rw [count_finAssocFracIdeal]

  have hprod : finIdeleExponentAt F w (∏ v ∈ s, (localUnit (𝓞 F) F v (uniformizerUnit F v)) ^
        (FractionalIdeal.count F v ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)).toNat)
      = ∑ v ∈ s, (FractionalIdeal.count F v
          ((I : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)).toNat *
            finIdeleExponentAt F w (localUnit (𝓞 F) F v (uniformizerUnit F v)) := by
    induction s using Finset.induction_on with
    | empty => simp [finIdeleExponentAt_one]
    | insert v t hvt ih =>
        rw [Finset.prod_insert hvt, finIdeleExponentAt_mul, ih, Finset.sum_insert hvt]
        congr 1
        induction (FractionalIdeal.count F v _).toNat with
        | zero => simp [finIdeleExponentAt_one]
        | succ n ihn => rw [pow_succ, finIdeleExponentAt_mul, ihn]; push_cast; ring
  rw [hprod]
  simp_rw [finIdeleExponentAt_localUnit_uniformizer, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s w]
  by_cases hws : w ∈ s
  · rw [ite_eq_left hws, Int.toNat_of_nonneg (FractionalIdeal.count_coe_nonneg F w _)]
  · rw [ite_eq_right hws]
    simp only [hs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hws
    exact hws.symm

def classSq : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F) := powMonoidHom 2

omit [NumberField F] in
@[simp] theorem classSq_apply (C : ClassGroup (𝓞 F)) : classSq F C = C ^ 2 := rfl

open scoped Classical in

noncomputable def classRepFinIdele (C : ClassGroup (𝓞 F) ⧸ (classSq F).range) :
    (FiniteAdeleRing (𝓞 F) F)ˣ :=
  if C = 1 then 1
  else Function.surjInv
    ((QuotientGroup.mk'_surjective (classSq F).range).comp (contentHomFin_surjective F)) C

theorem classRepFinIdele_spec (C : ClassGroup (𝓞 F) ⧸ (classSq F).range) :
    QuotientGroup.mk' (classSq F).range (contentHomFin F (classRepFinIdele F C)) = C := by
  classical
  unfold classRepFinIdele
  split_ifs with hC
  · simp [hC]
  · exact Function.surjInv_eq
      ((QuotientGroup.mk'_surjective (classSq F).range).comp (contentHomFin_surjective F)) C

noncomputable def finIdeleDiag : (FiniteAdeleRing (𝓞 F) F)ˣ →* AdelicGL2 (𝓞 F) F :=
  diagOne.comp (Units.map (finIncl (𝓞 F) F))

theorem injective_finIdeleDiag : Function.Injective (finIdeleDiag F) := by
  intro δ₁ δ₂ h
  have h00 := congrArg (fun g : AdelicGL2 (𝓞 F) F =>
    ((g : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F)) 0 0).2) h
  simp only [finIdeleDiag, MonoidHom.comp_apply, diagOne_coe_apply, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Units.coe_map, finIncl_apply_snd] at h00
  exact Units.ext h00

noncomputable def classRepEmbedding :
    (ClassGroup (𝓞 F) ⧸ (classSq F).range) ↪ AdelicGL2 (𝓞 F) F :=
  ⟨fun C => finIdeleDiag F (classRepFinIdele F C),
    (injective_finIdeleDiag F).comp (Function.LeftInverse.injective
      (g := fun δ => QuotientGroup.mk' (classSq F).range (contentHomFin F δ))
      (classRepFinIdele_spec F))⟩

theorem classRepEmbedding_apply (C : ClassGroup (𝓞 F) ⧸ (classSq F).range) :
    classRepEmbedding F C = finIdeleDiag F (classRepFinIdele F C) := rfl

noncomputable def classRepTranslates : Finset (AdelicGL2 (𝓞 F) F) :=
  haveI := Fintype.ofFinite (ClassGroup (𝓞 F) ⧸ (classSq F).range)
  Finset.univ.map (classRepEmbedding F)

noncomputable def classRepSiegelSet (c u d₁ d₂ : ℝ) : Set (AdelicGL2 (𝓞 F) F) :=
  ⋃ x ∈ classRepTranslates F, (· * x) '' centreCutSiegelSet F c u d₁ d₂

def productionPinsGeneralOf (c u d₁ d₂ : ℝ) (_hd : d₁ < d₂) : CarrierPins F :=
  productionPinsOf F
    (classRepSiegelSet F c u d₁ d₂)
    (fun N => levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F)
    (fun v => heckeGen (𝓞 F) F v)
    (adelicBox F)

def productionPinsGeneral : CarrierPins F :=
  productionPinsGeneralOf F (1/2 : ℝ) 1 (1/2) 2 (by norm_num)

@[simp] theorem productionPinsGeneralOf_D (c u d₁ d₂ : ℝ) (hd : d₁ < d₂) :
    (productionPinsGeneralOf F c u d₁ d₂ hd).D = classRepSiegelSet F c u d₁ d₂ := rfl

@[simp] theorem productionPinsGeneralOf_μ (c u d₁ d₂ : ℝ) (hd : d₁ < d₂) :
    (productionPinsGeneralOf F c u d₁ d₂ hd).μ = adelicGLHaar (Fin 2) (𝓞 F) F := rfl

@[simp] theorem productionPinsGeneralOf_U (c u d₁ d₂ : ℝ) (hd : d₁ < d₂) (N : Ideal (𝓞 F)) :
    (productionPinsGeneralOf F c u d₁ d₂ hd).U N =
      levelOne (𝓞 F) F N ⊓ finiteAdelicGL2Subgroup F := rfl

@[simp] theorem productionPinsGeneral_D :
    (productionPinsGeneral F).D = classRepSiegelSet F (1/2 : ℝ) 1 (1/2) 2 := rfl

end AutomorphicForm

end
