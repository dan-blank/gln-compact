import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.FrameBasis
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ActionByAdditiveCharacter
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaActionTranslation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IdealOfTranslation
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_iff_forall_exists_thetaPt_act_eq


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S : Type} [CommRing S] (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (X : FramedPolarisedAbelianScheme g N n S)
    (σ' : ((i : Fin g) → ZMod (δ i)) →
      Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤))
    (hσ' : ∀ i : Fin (N + 1),
      σ' (e i) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (X.frame.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
            (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤))) :
    X.IsThetaAdapted δ e ↔
      (∀ h : (i : Fin g) → ZMod (δ i), ∃ θ : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))),
        ∀ h' : (i : Fin g) → ZMod (δ i), θ.act (σ' h') = σ' (h + h')) ∧
      (∀ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1), ∃ η : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))),
        ∀ h : (i : Fin g) → ZMod (δ i), η.act (σ' h) = Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (ζ ^ (c h).val) • σ' h) := by
  classical
  have hpowmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % (N + 1)) := by
    intro m; conv_lhs => rw [← Nat.mod_add_div m (N + 1), pow_add, pow_mul, hζ, one_pow, mul_one]

  let χS : (((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) → AddChar ((i : Fin g) → ZMod (δ i)) S := fun cc =>
    { toFun := fun hh => ζ ^ (cc hh).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro a a'
        simp only [map_add]
        rw [ZMod.val_add, ← hpowmod, pow_add] }
  have hχS : ∀ cc hh, χS cc hh = ζ ^ (cc hh).val := fun _ _ => rfl
  constructor
  · rintro ⟨F, hF⟩
    have hFσ : ∀ hh, F.σ hh = σ' hh := by
      intro hh
      obtain ⟨i, rfl⟩ := e.surjective hh
      rw [hF i, hσ' i]
    refine ⟨fun h => ⟨F.lift h, fun h' => ?_⟩, fun cc => ⟨F.dualLift (χS cc), fun h => ?_⟩⟩
    · rw [← hFσ, ← hFσ, F.lift_act]
    · rw [← hFσ, F.dualLift_act, hχS]
  · rintro ⟨hlift, hdual⟩
    choose θ hθ using hlift
    choose η hη using hdual
    have hall := fun χ : AddChar ((i : Fin g) → ZMod (δ i)) S =>
      AlgebraicGeometry.Polarisation.ThetaPt.exists_forall_act_eq_baseScalar_addChar_smul_of_forall_addMonoidHom
        X.f X.L X.pol (𝟙 _) N ζ hζ hζu δ e σ' η hη χ
    refine ⟨{ σ := σ'
              basis := AlgebraicGeometry.FramedPolarisedAbelianScheme.bijective_sum_baseScalar_smul_of_eq_pullbackLocalSection_frame
                δ e X σ' hσ'
              lift := θ
              dualLift := fun χ => (hall χ).choose
              lift_act := fun h h' => hθ h h'
              dualLift_act := fun χ h => (hall χ).choose_spec h }, fun i => hσ' i⟩
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_iff_forall_exists_thetaPt_act_eq
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_iff_forall_exists_thetaPt_act_eq
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S : Type} [CommRing S] (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (X : FramedPolarisedAbelianScheme g N n S)
    (σ' : ((i : Fin g) → ZMod (δ i)) →
      Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤))
    (hσ' : ∀ i : Fin (N + 1),
      σ' (e i) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (X.frame.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
            (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤))) :
    X.IsThetaAdapted δ e ↔
      (∀ h : (i : Fin g) → ZMod (δ i), ∃ θ : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))),
        ∀ h' : (i : Fin g) → ZMod (δ i), θ.act (σ' h') = σ' (h + h')) ∧
      (∀ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1), ∃ η : ThetaPt X.f X.L X.pol (𝟙 (Spec (CommRingCat.of S))),
        ∀ h : (i : Fin g) → ZMod (δ i), η.act (σ' h) = Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (ζ ^ (c h).val) • σ' h) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isThetaAdapted_iff_forall_exists_thetaPt_act_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S : Type} [CommRing S] (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (X : FramedPolarisedAbelianScheme g N n S) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T) (Y : FramedPolarisedAbelianScheme g N n T),
      FramedPolarisedAbelianScheme.IsPullback φ X Y → (Y.IsThetaAdapted δ e ↔ J.map φ = ⊥) := by
  classical

  let π : ((i : Fin g) → ZMod (δ i)) → Equiv.Perm (Fin (N + 1)) := fun h => (e.trans (Equiv.addLeft h)).trans e.symm
  have hπ : ∀ h i, π h i = e.symm (h + e i) := fun h i => rfl
  let P : ((i : Fin g) → ZMod (δ i)) → Matrix (Fin (N + 1)) (Fin (N + 1)) S := fun h => (π h).permMatrix S
  have hP : ∀ h i j, P h i j = if j = e.symm (h + e i) then 1 else 0 := by
    intro h i j
    simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, hπ]
    simp only [eq_comm]
  have hPU : ∀ h, IsUnit (P h) := by
    intro h
    have : P h = Matrix.permMatrixHom (R := S) (π h)⁻¹ := by simp [P, Matrix.permMatrixHom]
    rw [this]; exact (Group.isUnit _).map _
  let D : (((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) → Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
    fun c => Matrix.diagonal fun i => ζ ^ (c (e i)).val
  have hζU : IsUnit ζ := IsUnit.of_pow_eq_one hζ (Nat.succ_ne_zero N)
  have hDU : ∀ c, IsUnit (D c) := by
    intro c
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun i => hζU.pow _

  choose Jp hJp using fun h => AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_exists_translate_comp_eq_iff_map_eq_bot X (P h) (hPU h)
  choose Jd hJd using fun c => AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_exists_translate_comp_eq_iff_map_eq_bot X (D c) (hDU c)
  have : Finite (((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1)) :=
    Finite.of_injective (fun c : ((i : Fin g) → ZMod (δ i)) →+ ZMod (N + 1) => (c : ((i : Fin g) → ZMod (δ i)) → ZMod (N + 1)))
      (fun a b hab => DFunLike.coe_injective hab)
  refine ⟨(⨆ h, Jp h) ⊔ ⨆ c, Jd c, ?_, ?_⟩
  · exact Submodule.FG.sup (Submodule.fg_iSup _ fun h => (hJp h).1) (Submodule.fg_iSup _ fun c => (hJd c).1)
  intro T _ φ Y hY

  have hζT : (φ ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζuT : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (φ ζ) ^ j) := by
    intro j hj hj'; have := (hζu j hj hj').map φ; simpa using this
  let σ' : ((i : Fin g) → ZMod (δ i)) →
      Γ((Scheme.Modules.pullback (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))))).obj Y.pol, ⊤) :=
    fun hh => (Scheme.Modules.pullbackLocalSection (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) (Y.frame.σ (e.symm hh)) :
      Γ((Scheme.Modules.pullback (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))))).obj Y.pol,
        (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) ⁻¹ᵁ ⊤))
  have hσ' : ∀ i : Fin (N + 1), σ' (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) (Y.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))))).obj Y.pol,
          (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) ⁻¹ᵁ ⊤)) := by
    intro i; simp only [σ', Equiv.symm_apply_apply]
  rw [AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_iff_forall_exists_thetaPt_act_eq δ e (φ ζ) hζT hζuT Y σ' hσ',
    Ideal.map_sup, Ideal.map_iSup, Ideal.map_iSup, sup_eq_bot_iff, iSup_eq_bot, iSup_eq_bot]

  have hscal : ∀ r : T,
      (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))).app ⊤
          ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom r)) =
        Polarisation.baseScalar Y.f (𝟙 (Spec (CommRingCat.of T))) r := by
    intro r
    have h1 : Y.f.appLE ⊤ ⊤ le_top = Y.f.appTop := by simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [h1]
    show (Y.f.appTop ≫ (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))).appTop).hom _ =
      (pullback.snd Y.f (𝟙 (Spec (CommRingCat.of T)))).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom r)
    rw [← Scheme.Hom.comp_appTop, pullback.condition, Category.comp_id]
  refine and_congr (forall_congr' fun h => ?_) (forall_congr' fun c => ?_)
  ·
    obtain ⟨XU, hXU⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame Y ((P h).map φ)
      ((hPU h).map φ.mapMatrix)
    obtain ⟨P', h1, h2, hXUeq, hP'σ⟩ := hXU
    rw [← (hJp h).2 T φ Y hY P' (fun i => by rw [hP'σ i]; rfl)]
    rw [← AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_thetaPt_act_eq_iff_exists_translate_comp_toProj_eq Y P']
    have hP'i : ∀ i, P'.σ i = Y.frame.σ (e.symm (h + e i)) := by
      intro i
      rw [hP'σ i, Finset.sum_eq_single (e.symm (h + e i))]
      · rw [Matrix.map_apply, hP, ite_eq_left rfl, map_one, map_one, map_one, one_smul]
      · intro j _ hj
        rw [Matrix.map_apply, hP, ite_eq_right hj, map_zero, map_zero, map_zero, zero_smul]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    refine exists_congr fun θ => ⟨fun H i => ?_, fun H h' => ?_⟩
    · have := H (e i)
      rw [hσ' i] at this
      rw [hP'i]
      exact this
    · obtain ⟨i, rfl⟩ := e.surjective h'
      have := H i
      rw [hP'i] at this
      rw [hσ' i]
      exact this
  ·
    obtain ⟨XU, hXU⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame Y ((D c).map φ)
      ((hDU c).map φ.mapMatrix)
    obtain ⟨P', h1, h2, hXUeq, hP'σ⟩ := hXU
    rw [← (hJd c).2 T φ Y hY P' (fun i => by rw [hP'σ i]; rfl)]
    rw [← AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_thetaPt_act_eq_iff_exists_translate_comp_toProj_eq Y P']
    have hP'i : ∀ i, P'.σ i =
        ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ (ζ ^ (c (e i)).val)))) • Y.frame.σ i := by
      intro i
      rw [hP'σ i, Finset.sum_eq_single i]
      · rw [Matrix.map_apply]
        simp only [D, Matrix.diagonal_apply_eq]
      · intro j _ hj
        rw [Matrix.map_apply]
        simp only [D, Matrix.diagonal_apply_ne _ (Ne.symm hj), map_zero, zero_smul]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    have hrhs : ∀ i,
        (Scheme.Modules.pullbackLocalSection (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) (P'.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))))).obj Y.pol,
            (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) ⁻¹ᵁ ⊤)) =
        Polarisation.baseScalar Y.f (𝟙 (Spec (CommRingCat.of T))) ((φ ζ) ^ (c (e i)).val) • σ' (e i) := by
      intro i
      rw [hP'i, Scheme.Modules.pullbackLocalSection_smul, hscal, map_pow, hσ' i]
      rfl
    refine exists_congr fun θ => ⟨fun H i => ?_, fun H hh => ?_⟩
    · exact ((congrArg θ.act (hσ' i)).symm.trans (H (e i))).trans (hrhs i).symm
    · obtain ⟨i, rfl⟩ := e.surjective hh
      exact (congrArg θ.act (hσ' i)).trans ((H i).trans (hrhs i))
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation open AlgebraicGeometry hiding exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S : Type} [CommRing S] (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (X : FramedPolarisedAbelianScheme g N n S) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T) (Y : FramedPolarisedAbelianScheme g N n T),
      FramedPolarisedAbelianScheme.IsPullback φ X Y → (Y.IsThetaAdapted δ e ↔ J.map φ = ⊥) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot.solution
end
