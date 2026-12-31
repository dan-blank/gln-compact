import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Polynomial Module
open scoped Pointwise nonZeroDivisors
theorem isIntegral_iff_forall_valuationSubring {R E : Type} [CommRing R] [Field E] [Algebra R E] {a : E} : IsIntegral R a ↔ ∀ W : ValuationSubring E, (∀ r, algebraMap R E r ∈ W) → a ∈ W := by
  refine ⟨fun h W k => ?_, fun h => by_contra fun n => ?_⟩
  · let _ : Algebra R W := ((algebraMap R E).codRestrict W k).toAlgebra
    have : IsScalarTower R W E := .of_algebraMap_eq fun _ => rfl
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).1 h.tower_top
    exact y.2
  · have : IsIntegrallyClosedIn (integralClosure R E).toSubring E := Subring.isIntegrallyClosedIn_iff.2 fun a h => isIntegral_trans (A := integralClosure R E) a h
    obtain ⟨V, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure R E).toSubring) n
    exact b (h V fun r => a isIntegral_algebraMap)
theorem l1_cl {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [CharP E p] (Φ : Subfield E) (B : Finset E) {u : E} (ub : u ∈ B) (hΦ : ∀ g ∈ B, g ∈ Φ) {O : ValuationSubring E} (uo : u ∉ O)
    (hB : ∀ g ∈ B, ∀ W : ValuationSubring E, u ∈ W → g ∈ W) : ∃ a ∈ Φ, a ≠ 0 ∧ ∀ W : ValuationSubring E, u ∈ W → a ∈ W ∧ (W.valuation a < 1 ↔ ∀ g ∈ B, W.valuation g < 1) := by
  classical
  let _ := ZMod.algebra E p
  have c0 : ∀ (T : Subring E) c, algebraMap (ZMod p) E c ∈ T := fun T c => by
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    rw [map_intCast]; exact intCast_mem _ _
  have c1 : ∀ T : Subring E, u ∈ T → ∀ q : (ZMod p)[X], aeval u q ∈ T := fun T m q => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (c0 T _) (pow_mem m _)
  let _ : Algebra (ZMod p)[X] E := (aeval u).toRingHom.toAlgebra
  have : FaithfulSMul (ZMod p)[X] E := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 fun a => uo (isIntegral_iff_forall_valuationSubring.1 a.isIntegral O (c0 O.toSubring)))
  let K := FractionRing (ZMod p)[X]
  let _ : Algebra K E := FractionRing.liftAlgebra _ E
  have := FractionRing.isScalarTower_liftAlgebra (ZMod p)[X] E
  have : CharP K p := (algebraMap K E).charP (algebraMap K E).injective p
  have ig : ∀ g : B, IsIntegral (ZMod p)[X] g.1 := fun g => isIntegral_iff_forall_valuationSubring.2 fun W k => hB g g.2 W (by simpa [RingHom.algebraMap_toAlgebra] using k X)
  have : ∀ g : B, ∃ e : ℕ, IsSeparable K (g.1 ^ p ^ e) := fun g => by
    obtain ⟨e, q, a, b⟩ := exists_separable_of_irreducible p (minpoly.irreducible (ig g).tower_top (A := K)) hp.out.ne_zero
    exact ⟨e, a.of_dvd (minpoly.dvd _ _ (by rw [← expand_aeval, b, minpoly.aeval]))⟩
  choose e he using this
  let F := adjoin K (Set.range fun g : B => g.1 ^ p ^ e g)
  have : FiniteDimensional K F := finiteDimensional_adjoin (by rintro _ ⟨g, rfl⟩; exact (he g).isIntegral)
  have : Algebra.IsSeparable K F := (isSeparable_adjoin_iff_isSeparable K E).2 (by rintro _ ⟨g, rfl⟩; exact he g)
  let S := integralClosure (ZMod p)[X] F
  have := IsIntegralClosure.isDedekindDomain (ZMod p)[X] K F S
  have := ClassGroup.fintypeOfAdmissibleOfFinite (S := S) K F (cardPowDegreeIsAdmissible (Fq := ZMod p))
  have ii : ∀ a : F, a ∈ S ↔ IsIntegral (ZMod p)[X] a.1 := fun a => (isIntegral_algHom_iff (⟨algebraMap F E, fun _ => rfl⟩ : F →ₐ[(ZMod p)[X]] E) Subtype.val_injective).symm
  let y : B → S := fun g => ⟨⟨_, subset_adjoin _ _ ⟨g, rfl⟩⟩, (ii _).2 ((ig g).pow _)⟩
  let I : (Ideal S)⁰ := ⟨Ideal.span (Set.range y), mem_nonZeroDivisors_of_ne_zero fun o => uo (by
    have : u ^ p ^ e ⟨u, ub⟩ = 0 := congrArg (·.1.1) (Ideal.span_eq_bot.1 o (y ⟨u, ub⟩) ⟨_, rfl⟩)
    rw [(pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)).1 this]; exact zero_mem _)⟩
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff (I ^ Fintype.card (ClassGroup S)).2).1 ((map_pow _ I _).trans pow_card_eq_one)
  refine ⟨a.1.1, (adjoin_le_iff (T := Φ.toIntermediateField fun c => ?_)).2 (by rintro _ ⟨g, rfl⟩; exact pow_mem (hΦ g g.2) _) a.1.2, fun o => ?_, fun W m => ?_⟩
  · obtain ⟨b, c, -, rfl⟩ := IsFractionRing.div_surjective (A := (ZMod p)[X]) c
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (c1 Φ.toSubring (hΦ u ub) b) (c1 Φ.toSubring (hΦ u ub) c)
  · rw [show a = 0 from Subtype.ext (Subtype.ext o), Submodule.span_zero_singleton] at ha
    exact nonZeroDivisors.coe_ne_zero _ ha
  have k : ∀ s : S, s.1.1 ∈ W := fun s => isIntegral_iff_forall_valuationSubring.1 ((ii _).1 s.2) W (c1 W.toSubring m)
  let j : S →+* W := ((algebraMap F E).comp (algebraMap S F)).codRestrict W k
  have k' : ∀ s : S, s ∈ (IsLocalRing.maximalIdeal W).comap j ↔ W.valuation s.1.1 < 1 := fun s => W.valuation_lt_one_iff (j s)
  refine ⟨k a, ?_⟩
  rw [← k', ← Submodule.span_singleton_le_iff_mem, ← ha, SubmonoidClass.coe_pow, Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero, Ideal.span_le, Set.range_subset_iff, Subtype.forall]
  exact forall₂_congr fun g n => (k' _).trans (by rw [map_pow, pow_lt_one_iff_of_nonneg zero_le (pow_ne_zero _ hp.out.ne_zero)])
variable {p : ℕ} {X : S.CharPTower p}
theorem l1_ne {W s} (h : X.IsParameterAtPlace W s) : W.valuation s ≠ 0 := fun o => h.1.1 (top_unique fun a _ => by_contra fun n => n (by
  have := h.2.2.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 fun l => n ((W.valuation_le_one_iff a).1 l)))
  rw [o, le_zero_iff, map_eq_zero, inv_eq_zero] at this
  rw [this]; exact zero_mem _))
end ProPGrothendieck.CurveTowers.A.H
