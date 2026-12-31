import AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places
import AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.DedekindModels

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E]

theorem isDiscreteValuationRing_of_dedekind (B : Type) [CommRing B] [IsDedekindDomain B] [Algebra B E] [IsFractionRing B E]
    {w : ValuationSubring E} (hw : w ≠ ⊤) (hB : ∀ b, algebraMap B E b ∈ w) : IsDiscreteValuationRing w := by
  let p : Ideal B := (IsLocalRing.maximalIdeal w).comap ((algebraMap B E).codRestrict w hB)
  have hinv (s : B) (hs : s ∉ p) : (algebraMap B E s)⁻¹ ∈ w := by
    by_contra hn
    exact hs (ValuationSubring.coe_mem_nonunits_iff.1 (w.mem_nonunits_iff_or.2 (Or.inr hn)))
  have hp : p ≠ ⊥ := fun h0 => hw (top_unique fun x _ => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    rw [div_eq_mul_inv]
    exact mul_mem (hB a) (hinv b (by rw [h0]; exact nonZeroDivisors.ne_zero hb)))
  let v : IsDedekindDomain.HeightOneSpectrum B := ⟨p, Ideal.comap_isPrime _ _, hp⟩
  have hle : v.valuationSubringAtPrime E ≤ w := by
    rintro x ⟨a, s, hs, rfl⟩
    exact mul_mem (hB a) (hinv s hs)
  rw [← ValuationSubring.eq_of_le_of_ne_top _ hle hw]
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  infer_instance

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem IsPlace.isDiscreteValuationRing [CharZero k] [FiniteDimensional F E] (hF : IsCurve k F) {w : ValuationSubring E}
    (hw : IsPlace k w) : IsDiscreteValuationRing w := by
  obtain ⟨t, ht, hfin, htw⟩ : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F ∧ algebraMap F E t ∈ w := by
    obtain ⟨t, ht, hfin⟩ := hF.finite
    rcases w.mem_or_inv_mem (algebraMap F E t) with h | h
    · exact ⟨t, ht, hfin, h⟩
    · refine ⟨t⁻¹, fun h' => ht (IsAlgebraic.inv_iff.1 h'), ?_, by rwa [map_inv₀]⟩
      have : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
        (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k t)))
        (IntermediateField.adjoin_simple_le_iff.2 (inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
      rwa [this]
  let A := Algebra.adjoin k {t}
  have : IsPrincipalIdealRing A :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).toRingEquiv.surjective
  have : FiniteDimensional k⟮t⟯ E := .trans k⟮t⟯ F E
  have : CharZero k⟮t⟯ := algebraRat.charZero _
  have : IsScalarTower A k⟮t⟯ E := .of_algebraMap_eq fun _ => rfl
  have := integralClosure.isDedekindDomain A k⟮t⟯ E
  have := integralClosure.isFractionRing_of_finite_extension (A := A) k⟮t⟯ E
  refine isDiscreteValuationRing_of_dedekind (integralClosure A E) hw.ne fun b => ?_
  have hA (a : A) : algebraMap A E a ∈ w := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨p, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k t).le ha
    change algebraMap F E (Polynomial.aeval t p) ∈ w
    rw [← Polynomial.aeval_algebraMap_apply]
    exact hw.aeval_mem htw p
  let := ((algebraMap A E).codRestrict w hA).toAlgebra
  have : IsScalarTower A w E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (b.2.tower_top : IsIntegral w b.1)
  exact (show (y : E) = algebraMap _ E b from hy) ▸ y.2

theorem exists_inertial_lift [IsGalois F E] (L : IntermediateField F E) (w : ValuationSubring E) (σ : L ≃ₐ[F] L)
    (hσ : Inertial (w.comap (algebraMap L E)) σ) : ∃ τ : E ≃ₐ[F] E, Inertial w τ ∧ ∀ x : L, τ x = σ x := by
  have : Normal L E := .tower_top_of_normal F L E
  let τ : E ≃ₐ[F] E := σ.liftNormal E
  have hτ (x : L) : τ (algebraMap L E x) = algebraMap L E (σ x) := σ.liftNormal_commutes E x
  have hc : Carries τ (push τ.symm w) w := fun x => by simp [push]
  have hm (a : L) : algebraMap L E a ∈ w ↔ algebraMap L E a ∈ push τ.symm w := by
    rw [← hc, hτ]; exact (hσ.1 a).symm
  have : IsLocalHom hc.hom := ⟨fun x hx => by
    by_contra h
    exact ValuationSubring.coe_mem_nonunits_iff.1 (show ((hc.hom x : w) : E) ∈ _ from
      (hc.nonunits x).2 (ValuationSubring.coe_mem_nonunits_iff.2 h)) hx⟩
  have key (x y : w) : IsLocalRing.residue w x = IsLocalRing.residue w y ↔ (x : E) - y ∈ w.nonunits := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]; rfl
  obtain ⟨g, hg, hg'⟩ := exists_conj_residue hm (IsLocalRing.residue w) ((IsLocalRing.residue w).comp hc.hom) fun a ha => by
    refine Eq.symm ((key _ _).2 ?_)
    have := (ValuationSubring.mem_nonunits_iff_or _).1 (hσ.2 a ha)
    rw [Carries.coe_hom, hτ, ← map_sub, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero]
    exact this
  refine ⟨τ * g.restrictScalars F, ⟨fun x => (hc _).trans (hg x), fun x hx => (key _ _).1 (hg' ⟨x, hx⟩)⟩, fun x => ?_⟩
  exact (congrArg τ (g.commutes x)).trans (hτ x)

theorem Inertial.eq_one [CharZero k] {S : Set (ValuationSubring F)} (j : E →ₐ[F] unr k F S) {w : ValuationSubring E}
    (hw : IsPlace k w) (hS : w.comap (algebraMap F E) ∉ S) {σ : E ≃ₐ[F] E} (hσ : Inertial w σ) : σ = 1 := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap k F).injective).1 inferInstance
  let j' : E →ₐ[F] AlgebraicClosure F := (unr k F S).val.comp j
  let e : E ≃ₐ[F] j'.fieldRange := AlgEquiv.ofInjectiveField j'
  have he : ∀ x, (e x : AlgebraicClosure F) = j' x := fun _ => rfl
  let _ := j'.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algHom j'
  have : IsScalarTower k E (AlgebraicClosure F) := .of_algHom (j'.restrictScalars k)
  have : Algebra.IsAlgebraic E (AlgebraicClosure F) := .tower_top (K := F) E
  obtain ⟨W, rfl⟩ := exists_comap_eq (E := AlgebraicClosure F) w
  have h1 : Inertial (W.comap (algebraMap j'.fieldRange _)) (e.symm.trans (σ.trans e)) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩ <;> obtain ⟨x, rfl⟩ := e.surjective x
    · simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
      exact hσ.1 x
    · have := hσ.2 x hx
      rw [ValuationSubring.mem_nonunits_iff_or] at this ⊢
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, ← map_sub, ← map_inv₀, map_eq_zero]
      exact this
  obtain ⟨τ, hτ, h2⟩ := exists_inertial_lift _ W _ h1
  have h3 : W.comap (algebraMap F _) ∉ S := by
    rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at hS
  ext x
  have h4 := (mem_unr_iff k F S _).1 (j x).2 W τ ((isPlace_comap_iff W).1 hw) h3 hτ
  have h5 := h2 (e x)
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, he] at h5
  exact j'.injective (h5.symm.trans h4)

theorem isUnramifiedAt_of_unr [CharZero k] [FiniteDimensional F E] {S : Set (ValuationSubring F)} (j : E →ₐ[F] unr k F S)
    (A : Type) {B : Type} [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [CommRing B] [Algebra A B] [Algebra B E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A F E]
    [IsIntegralClosure B A E] (w : ValuationSubring E) (hB : ∀ b : B, algebraMap B E b ∈ w)
    (hS : IsPlace k w → w.comap (algebraMap F E) ∉ S) : Algebra.IsUnramifiedAt A (centreIdeal w hB) := by
  let _ := j.toAlgebra
  have : IsScalarTower F E (unr k F S) := .of_algHom j
  let M := IntermediateField.normalClosure F E (unr k F S)
  have : IsScalarTower k E M := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : Algebra.IsAlgebraic E M := .tower_top (K := F) E
  refine isUnramifiedAt_centre (F := F) (M := M) k w hB ?_
  rintro W rfl σ hσ
  by_cases hW : W = ⊤
  · subst hW
    refine AlgEquiv.ext fun x => sub_eq_zero.1 ?_
    simpa [ValuationSubring.mem_nonunits_iff_or] using hσ.2 x trivial
  have hp : IsPlace k W := ⟨hW, fun a => by
    have := hB (algebraMap A B (algebraMap k A a))
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F E, ← IsScalarTower.algebraMap_apply k A F,
      ← IsScalarTower.algebraMap_apply] at this
    rw [IsScalarTower.algebraMap_apply k E M]
    exact this⟩
  refine Inertial.eq_one M.val hp ?_ hσ
  have := hS ((isPlace_comap_iff W).2 hp)
  rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq] at this

theorem etale_of_isIntegralClosure [CharZero k] (hF : IsCurve k F) [FiniteDimensional F E]
    {S : Set (ValuationSubring F)} (j : E →ₐ[F] unr k F S)
    (A B : Type) [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [CommRing B] [Algebra A B] [Algebra B E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A F E]
    [IsIntegralClosure B A E] (hS : ∀ v : ValuationSubring F, IsPlace k v → (∀ a : A, algebraMap A F a ∈ v) → v ∉ S) :
    Algebra.Etale A B := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap k F).injective).1 inferInstance
  have : IsDomain B := (IsIntegralClosure.algebraMap_injective B A E).isDomain _
  have := IsIntegralClosure.finite A F E B
  have : FaithfulSMul A E := .trans A F E
  have : FaithfulSMul A B := .tower_bot A B E
  have : FaithfulSMul B E := (faithfulSMul_iff_algebraMap_injective _ _).2 (IsIntegralClosure.algebraMap_injective B A E)
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FormallyUnramified A B := Algebra.formallyUnramified_iff_forall.2 fun ⟨q, _⟩ => by
    obtain ⟨w, hB, rfl⟩ := exists_centre_eq (L := E) q
    refine isUnramifiedAt_of_unr j A w hB fun hw => hS _ ((isPlace_comap_iff w).2 hw) fun a => ?_
    have := hB (algebraMap A B a)
    rwa [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F E] at this
  exact Algebra.Etale.of_formallyUnramified_of_flat

end SectionsAndComplements.FunctionField₂
