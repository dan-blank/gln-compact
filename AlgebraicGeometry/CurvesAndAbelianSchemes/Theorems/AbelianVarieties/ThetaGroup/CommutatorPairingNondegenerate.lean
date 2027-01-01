import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.BaseChangeHom
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ScalarAction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.MulAction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.Extensionality
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.BaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.GeometricPointLift
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ActionLinear
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.SectionsFaithful
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannScalarOneTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.OneAction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.RiemannCommutatorLevelPairingTensorPowers
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslationIsoAlgClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.KernelIffTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PrincipalRootDegreeNeZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoOverProductRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianIdentityOfQuotientFibre

namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isAlgClosed_typePoints_thetaPt_of_idempotent_ne_zero


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace N1Aux

theorem exists_isAlgClosed_ringHom_map_eq_one_of_isIdempotentElem
    {R : Type} [CommRing R] (ε : R) (hε : IsIdempotentElem ε) (hε0 : ε ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (φ : R →+* k), φ ε = 1 := by
  classical

  have hnn : ¬ IsNilpotent ε := by
    rintro ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [pow_zero] at hn; exact hε0 (by rw [← one_mul ε, hn, zero_mul])
    · apply hε0
      have : ε ^ n = ε := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        exact hε.pow_succ_eq m
      rw [← this, hn]
  have : ∃ 𝔭 : Ideal R, 𝔭.IsPrime ∧ ε ∉ 𝔭 := by
    by_contra h
    push Not at h
    apply hnn
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro J hJ
    exact h J hJ
  obtain ⟨𝔭, h𝔭, hε𝔭⟩ := this
  have := h𝔭
  let k : Type := AlgebraicClosure (FractionRing (R ⧸ 𝔭))
  let g : R ⧸ 𝔭 →+* k := (algebraMap (FractionRing (R ⧸ 𝔭)) k).comp (algebraMap (R ⧸ 𝔭) (FractionRing (R ⧸ 𝔭)))
  have hg : Function.Injective g :=
    (algebraMap (FractionRing (R ⧸ 𝔭)) k).injective.comp (IsFractionRing.injective (R ⧸ 𝔭) (FractionRing (R ⧸ 𝔭)))
  refine ⟨k, inferInstance, inferInstance, g.comp (Ideal.Quotient.mk 𝔭), ?_⟩
  have hne : (g.comp (Ideal.Quotient.mk 𝔭)) ε ≠ 0 := by
    rw [RingHom.comp_apply, map_ne_zero_iff g hg, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hε𝔭
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hε.map (g.comp (Ideal.Quotient.mk 𝔭))) with h | h
  · exact absurd h hne
  · exact h

end N1Aux

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.PolarisedDescentProductIso (mul_val_congr')
open N1Aux in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_isAlgClosed_typePoints_thetaPt_of_idempotent_ne_zero
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] [Algebra S R]
    (ζ : R) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S R))) u.f)
    (hx0 : x 0 = u.L.one _) (hx : ∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (h + h') = u.L.mul _ (x h) (x h'))
    (hxinj : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) (h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))),
      Spec.map (CommRingCat.ofHom sk) ≫ (x h).1 = Spec.map (CommRingCat.ofHom sk) ≫ (x h').1 → h = h')
    (hxK : ∀ (R'' : Type) [CommRing R''] [Algebra R R'']
      (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap R R'').comp (algebraMap S R)))) u.f),
      Polarisation.MemKernel u.f u.L u.pol _ y ↔
        ∃ (m : ℕ) (r : Fin m → R''), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))),
          Spec.map (CommRingCat.ofHom (algebraMap R'' (Localization.Away (r j)))) ≫ y.1 =
            Spec.map (CommRingCat.ofHom ((algebraMap R'' (Localization.Away (r j))).comp (algebraMap R R''))) ≫ (x h).1)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R)))) (hθ₀ : ∀ k, (θ₀ k).pt = x k)
    (e : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → Rˣ)
    (he : ∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))))).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) = baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))) (e k k' : R) • (θ₀ k').act ((θ₀ k).act s))
    (ε : ((((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) → R) (hε : CompleteOrthogonalIdempotents ε)
    (hεe : ∀ (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))), ε B * (e k k' : R) = ε B * ζ ^ (B k k').val)
    (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) (hB : ε B ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : R →+* K), φ (ε B) = 1 ∧
      ∃ (xK : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))) u.f)
        (θK : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R))))),
        (∀ h, (xK h).1 = Spec.map (CommRingCat.ofHom φ) ≫ (x h).1) ∧
        xK 0 = u.L.one _ ∧ (∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), xK (h + h') = u.L.mul _ (xK h) (xK h')) ∧
        Function.Injective xK ∧
        (∀ y : SchemeHomOver (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))) u.f, Polarisation.MemKernel u.f u.L u.pol _ y → ∃ h, y = xK h) ∧
        (∀ h, (θK h).pt = xK h) ∧
        (∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))))).obj u.pol, ⊤)),
          (θK k).act ((θK k').act s) =
            baseScalar u.f (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))) (φ ζ ^ (B k k').val) • (θK k').act ((θK k).act s)) := by
  classical

  obtain ⟨K, _, _, φ, hφ⟩ := exists_isAlgClosed_ringHom_map_eq_one_of_isIdempotentElem (ε B) (hε.idem B) hB
  refine ⟨K, inferInstance, inferInstance, φ, hφ, ?_⟩

  have hr : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)) =
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

  let xK : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) →
      SchemeHomOver (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))) u.f :=
    fun h => schemeHomOverComp (Spec.map (CommRingCat.ofHom φ)) hr (x h)

  have hid : Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _ := by rw [CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by rw [hid]; infer_instance
  have hg : IsPullback (𝟙 u.A) u.f u.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hid, Category.id_comp, Category.comp_id]⟩
  have hmul : ∀ {T : Scheme.{0}} (t'' : T ⟶ Spec (CommRingCat.of S)) (a b : SchemeHomOver t'' u.f),
      (u.L.mul t'' a b).1 ≫ 𝟙 u.A =
        (u.L.mul (t'' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)))
          ⟨a.1 ≫ 𝟙 u.A, by rw [Category.assoc, hg.w, ← Category.assoc, a.2]⟩
          ⟨b.1 ≫ 𝟙 u.A, by rw [Category.assoc, hg.w, ← Category.assoc, b.2]⟩).1 := by
    intro T t'' a b
    rw [Category.comp_id]
    exact mul_val_congr' u.L (by rw [hid, Category.comp_id]) a b _ _ (Category.comp_id _).symm (Category.comp_id _).symm
  let t := Spec.map (CommRingCat.ofHom (algebraMap S R))
  let t' := Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))
  have hr' : Spec.map (CommRingCat.ofHom φ) ≫ t = t' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by
    rw [hid, Category.comp_id]; exact hr
  let b : pullback u.f t' ⟶ pullback u.f t :=
    pullback.lift (pullback.fst u.f t') (pullback.snd u.f t' ≫ Spec.map (CommRingCat.ofHom φ))
      (by rw [pullback.condition, Category.assoc, hr])
  have hb₁ : b ≫ pullback.fst u.f t = pullback.fst u.f t' ≫ 𝟙 u.A := by rw [pullback.lift_fst, Category.comp_id]
  have hb₂ : b ≫ pullback.snd u.f t = pullback.snd u.f t' ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _
  let c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) ≅
      (Scheme.Modules.pullback (pullback.fst u.f t')).obj u.pol :=
    (Scheme.Modules.pullbackComp b (pullback.fst u.f t)).app u.pol ≪≫
      (Scheme.Modules.pullbackCongr (show b ≫ pullback.fst u.f t = pullback.fst u.f t' from pullback.lift_fst _ _ _)).app u.pol
  obtain ⟨β, hβpt, hβact, hβsc, -⟩ :=
    AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (RingHom.id S) u.L u.L (𝟙 u.A) hg
      hmul u.pol u.pol t t' φ hr' b hb₁ hb₂ c
  let θK : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol t' := fun h => β (θ₀ h)

  have hgrp : ∀ k k', θ₀ k * θ₀ k' = ThetaPt.ofScalar (e k k') * (θ₀ k' * θ₀ k) := by
    intro k k'
    apply AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u
    · simp only [ThetaPt.mul_pt, ThetaPt.ofScalar_pt, u.L.one_mul, hθ₀, ← hx, add_comm]
    · intro s
      rw [ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.ofScalar_act, he]
  have hφe : ∀ k k', φ (e k k' : R) = φ ζ ^ (B k k').val := by
    intro k k'
    have := congrArg φ (hεe B k k')
    rw [map_mul, map_mul, hφ, one_mul, one_mul, map_pow] at this
    exact this
  refine ⟨xK, θK, fun h => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show schemeHomOverComp _ hr (x 0) = _
    rw [hx0]; exact u.L.one_natural _ _ _ hr
  ·
    intro h h'
    show schemeHomOverComp _ hr (x (h + h')) = _
    rw [hx]; exact u.L.mul_natural _ _ _ hr _ _
  ·
    intro h h' hh
    exact hxinj K φ h h' (congrArg Subtype.val hh)
  ·
    intro y hy
    let : Algebra R K := φ.toAlgebra
    obtain ⟨m, r, hr1, hrj⟩ := (hxK K y).mp hy

    have hex : ∃ j, r j ≠ 0 := by
      by_contra hall
      push Not at hall
      have : Ideal.span (Set.range r) = ⊥ := by
        rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact hall j
      rw [this] at hr1
      exact bot_ne_top hr1
    obtain ⟨j, hj⟩ := hex
    obtain ⟨h, hh⟩ := hrj j
    refine ⟨h, Subtype.ext ?_⟩

    have hunit : IsUnit (r j) := isUnit_iff_ne_zero.mpr hj
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away (r j))))) := by
      have hbij : Function.Bijective (algebraMap K (Localization.Away (r j))) :=
        IsLocalization.atUnits K (Submonoid.powers (r j))
          (by rintro _ ⟨n, rfl⟩; exact hunit.pow n) |>.bijective
      let e : CommRingCat.of K ≅ CommRingCat.of (Localization.Away (r j)) :=
        (RingEquiv.ofBijective (algebraMap K (Localization.Away (r j))) hbij).toCommRingCatIso
      change IsIso (Spec.map e.hom)
      infer_instance
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away (r j))))), hh]
    show _ = _ ≫ Spec.map (CommRingCat.ofHom φ) ≫ (x h).1
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  ·
    intro h
    apply Subtype.ext
    have := hβpt (θ₀ h)
    rw [Category.comp_id, hθ₀] at this
    exact this
  ·
    intro k k' s
    have h1 : θK k * θK k' = ThetaPt.ofScalar (Units.map (φ : R →* K) (e k k')) * (θK k' * θK k) := by
      show β (θ₀ k) * β (θ₀ k') = _ * (β (θ₀ k') * β (θ₀ k))
      rw [← map_mul, hgrp, map_mul, map_mul, hβsc]
    have h2 := congrArg (fun θ : ThetaPt u.f u.L u.pol t' => θ.act s) h1
    simp only [ThetaPt.mul_act, ThetaPt.ofScalar_act] at h2
    rw [h2]
    congr 2
    show ((Units.map (φ : R →* K) (e k k') : Kˣ) : K) = φ ζ ^ (B k k').val
    rw [Units.coe_map]; exact hφe k k'
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isAlgClosed_typePoints_thetaPt_of_idempotent_ne_zero
end FermatProofs
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_comp_negMor_eq_negMor_comp_of_hom


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing.SmoothDimOverLocalRing (inv_natural)
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.comp_negMor_eq_negMor_comp_of_hom
    {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] (φ : S₁ →+* S₂)
    {A₁ A₂ : Scheme.{0}} {f₁ : A₁ ⟶ Spec (CommRingCat.of S₁)} {f₂ : A₂ ⟶ Spec (CommRingCat.of S₂)}
    (L₁ : RelativeGroupLaw S₁ f₁) (L₂ : RelativeGroupLaw S₂ f₂)
    (v : A₂ ⟶ A₁) (hv : v ≫ f₁ = f₂ ≫ Spec.map (CommRingCat.ofHom φ))
    (hom : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of S₂)) (P Q : SchemeHomOver t f₂),
      (L₂.mul t P Q).1 ≫ v =
        (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ v, by rw [Category.assoc, hv, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ v, by rw [Category.assoc, hv, ← Category.assoc, Q.2]⟩).1) :
    v ≫ negMor f₁ L₁ = negMor f₂ L₂ ≫ v := by

  set t₁ : A₂ ⟶ Spec (CommRingCat.of S₁) := f₂ ≫ Spec.map (CommRingCat.ofHom φ) with ht₁

  let vmap : SchemeHomOver f₂ f₂ → SchemeHomOver t₁ f₁ := fun P =>
    ⟨P.1 ≫ v, by rw [Category.assoc, hv, ← Category.assoc, P.2]⟩
  have hmul : ∀ P Q, vmap (L₂.mul f₂ P Q) = L₁.mul t₁ (vmap P) (vmap Q) := fun P Q =>
    Subtype.ext (hom A₂ f₂ P Q)
  let G₂ := L₂.pointGroup f₂
  let G₁ := L₁.pointGroup t₁
  have hone : vmap (L₂.one f₂) = L₁.one t₁ := by
    have h : vmap (L₂.one f₂) * vmap (L₂.one f₂) = vmap (L₂.one f₂) := by
      show L₁.mul t₁ _ _ = _
      rw [← hmul, L₂.one_mul]
    exact mul_left_cancel (h.trans (mul_one _).symm)
  have hinv : ∀ P, vmap (L₂.inv f₂ P) = L₁.inv t₁ (vmap P) := fun P => by
    have h : vmap (L₂.inv f₂ P) * vmap P = 1 := by
      show L₁.mul t₁ _ _ = L₁.one t₁
      rw [← hmul, L₂.inv_mul_cancel, hone]
    exact eq_inv_of_mul_eq_one_left h

  have hR : negMor f₂ L₂ ≫ v = (L₁.inv t₁ (vmap (idPt f₂))).1 := by
    show (vmap (L₂.inv f₂ (idPt f₂))).1 = _
    rw [hinv]

  have hL : v ≫ negMor f₁ L₁ = (L₁.inv t₁ (schemeHomOverComp v hv (idPt f₁))).1 := by
    show (schemeHomOverComp v hv (L₁.inv f₁ (idPt f₁))).1 = _
    rw [inv_natural L₁ f₁ t₁ v hv]
  rw [hL, hR]
  have hpt : schemeHomOverComp v hv (idPt f₁) = vmap (idPt f₂) :=
    Subtype.ext (show v ≫ (idPt f₁).1 = (idPt f₂).1 ≫ v by simp [idPt])
  rw [hpt]
end S_GoodReductionJacobian_RelativeGroupLaw_comp_negMor_eq_negMor_comp_of_hom
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_principalRoot_over_of_ringHom_of_forall_exists_principalRoot


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.PolarisedAbelianScheme"

namespace RootBC

open AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{0}}

theorem locIsoOnBase_of_iso {S : Type} [CommRing S] (g : X ⟶ Spec (CommRingCat.of S)) {M M' : X.Modules} (e : M ≅ M') :
    LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

end RootBC

open FermatProofs.RiemannThetaCommutatorLevelPairing.CommutatorLevelPairing (tensorPowCongrOfIso tensorPowPullbackIso)
open FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_faces_pullback_cube_iff_of_isPullback.CubeFacesBaseChange (pullbackCompCongr)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.PolarisedDescentProductIso (mul_val_congr')
open RootBC AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_principalRoot_over_of_ringHom_of_forall_exists_principalRoot
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    (S' : Type) [CommRing S'] [Algebra S S']
    (hroot : ∀ (L' : RelativeGroupLaw S' (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))),
      (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S'))
          (P Q : SchemeHomOver t' (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))),
          (L'.mul t' P Q).1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) =
            (u.L.mul (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
              ⟨P.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))), by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
              ⟨Q.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))), by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1) →
      ∃ (𝓛₀ : (pullback u.f (Spec.map (CommRingCat.ofHom (algebraMap S S')))).Modules) (a b : ℕ),
        1 ≤ a + b ∧ Scheme.Modules.IsInvertible 𝓛₀ ∧
        Polarisation.KernelTrivial (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S')))) L' 𝓛₀ ∧
        Polarisation.LocIsoOnBase (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
          ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))).obj u.pol)
          (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗
            Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback
              (Polarisation.negMor (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S')))) L')).obj 𝓛₀) b))
    {R : Type} [CommRing R] (χ : S' →+* R) (tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (htR : Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) = tR) :
    ∃ (LR : RelativeGroupLaw R (pullback.snd u.f tR))
      (_ : (∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of R))
          (P Q : SchemeHomOver t' (pullback.snd u.f tR)),
          (LR.mul t' P Q).1 ≫ pullback.fst u.f tR =
            (u.L.mul (t' ≫ tR)
              ⟨P.1 ≫ pullback.fst u.f tR, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
              ⟨Q.1 ≫ pullback.fst u.f tR, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1))
      (𝓛₀ : (pullback u.f tR).Modules) (a b : ℕ),
      1 ≤ a + b ∧ Scheme.Modules.IsInvertible 𝓛₀ ∧
      Polarisation.KernelTrivial (pullback.snd u.f tR) LR 𝓛₀ ∧
      Polarisation.LocIsoOnBase (pullback.snd u.f tR)
        ((Scheme.Modules.pullback (pullback.fst u.f tR)).obj u.pol)
        (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f tR) LR)).obj 𝓛₀) b) := by

  let ι' := Spec.map (CommRingCat.ofHom (algebraMap S S'))
  let L₁ : RelativeGroupLaw S' (pullback.snd u.f ι') := u.L.baseChange ι'
  have hcompat₁ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' (pullback.snd u.f ι')),
      (L₁.mul t' P Q).1 ≫ pullback.fst u.f ι' =
        (u.L.mul (t' ≫ ι')
          ⟨P.1 ≫ pullback.fst u.f ι', by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f ι', by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1 :=
    fun T t' P Q => congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_mul ι' u.L t' P Q)
  obtain ⟨𝓛₀, a, b, hab, hinv, hKT, hloc⟩ := hroot L₁ hcompat₁

  let LR : RelativeGroupLaw R (pullback.snd u.f tR) := u.L.baseChange tR
  have hyp379 : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t' (pullback.snd u.f tR)),
      (LR.mul t' P Q).1 ≫ pullback.fst u.f tR =
        (u.L.mul (t' ≫ tR)
          ⟨P.1 ≫ pullback.fst u.f tR, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f tR, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1 :=
    fun T t' P Q => congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_mul tR u.L t' P Q)

  let κ : pullback u.f tR ⟶ pullback u.f ι' :=
    pullback.lift (pullback.fst u.f tR) (pullback.snd u.f tR ≫ Spec.map (CommRingCat.ofHom χ))
      (by rw [Category.assoc, htR]; exact pullback.condition)
  have hκ1 : κ ≫ pullback.fst u.f ι' = pullback.fst u.f tR := pullback.lift_fst _ _ _
  have hκ2 : κ ≫ pullback.snd u.f ι' = pullback.snd u.f tR ≫ Spec.map (CommRingCat.ofHom χ) := pullback.lift_snd _ _ _
  have hκ : IsPullback κ (pullback.snd u.f tR) (pullback.snd u.f ι') (Spec.map (CommRingCat.ofHom χ)) := by
    have big : IsPullback (κ ≫ pullback.fst u.f ι') (pullback.snd u.f tR) u.f (Spec.map (CommRingCat.ofHom χ) ≫ ι') := by
      rw [hκ1, htR]; exact IsPullback.of_hasPullback _ _
    exact IsPullback.of_right big hκ2 (IsPullback.of_hasPullback _ _)

  have hmulκ : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t' (pullback.snd u.f tR)),
      (LR.mul t' P Q).1 ≫ κ =
        (L₁.mul (t' ≫ Spec.map (CommRingCat.ofHom χ))
          ⟨P.1 ≫ κ, by rw [Category.assoc, hκ.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ κ, by rw [Category.assoc, hκ.w, ← Category.assoc, Q.2]⟩).1 := by
    intro T t' P Q
    apply pullback.hom_ext
    · rw [Category.assoc, hκ1, hyp379, hcompat₁]
      apply mul_val_congr' u.L (by rw [Category.assoc, htR])
      · show P.1 ≫ pullback.fst u.f tR = (P.1 ≫ κ) ≫ pullback.fst u.f ι'
        rw [Category.assoc, hκ1]
      · show Q.1 ≫ pullback.fst u.f tR = (Q.1 ≫ κ) ≫ pullback.fst u.f ι'
        rw [Category.assoc, hκ1]
    · conv_lhs => rw [Category.assoc, hκ2, ← Category.assoc, (LR.mul t' P Q).2]
      exact ((L₁.mul (t' ≫ Spec.map (CommRingCat.ofHom χ)) _ _).2).symm

  have hinvR : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback κ).obj 𝓛₀) := hinv.pullback κ
  have hKTR : KernelTrivial (pullback.snd u.f tR) LR ((Scheme.Modules.pullback κ).obj 𝓛₀) :=
    KernelTrivial.pullback_of_isPullback χ hκ L₁ LR (fun t' P Q => hmulκ t' P Q) 𝓛₀ hinv hKT
  have hneg : κ ≫ negMor (pullback.snd u.f ι') L₁ = negMor (pullback.snd u.f tR) LR ≫ κ :=
    RelativeGroupLaw.comp_negMor_eq_negMor_comp_of_hom χ L₁ LR κ hκ.w (fun T t' P Q => hmulκ t' P Q)
  have hlocR := LocIsoOnBase.pullback_of_isPullback χ hκ hloc
  have E := LocIsoOnBase.equivalence (pullback.snd u.f tR)
  refine ⟨LR, hyp379, (Scheme.Modules.pullback κ).obj 𝓛₀, a, b, hab, hinvR, hKTR, ?_⟩
  refine E.trans (locIsoOnBase_of_iso _ (pullbackCompCongr hκ1 u.pol).symm) (E.trans hlocR (locIsoOnBase_of_iso _ ?_))
  exact pullbackTensorObjIso κ _ _ ≪≫
    (tensorPowPullbackIso κ 𝓛₀ a ⊗ᵢ
      (tensorPowPullbackIso κ _ b ≪≫ tensorPowCongrOfIso (pullbackCompCongr hneg 𝓛₀ ≪≫ (pullbackCompCongr rfl 𝓛₀).symm) b))
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_principalRoot_over_of_ringHom_of_forall_exists_principalRoot
end FermatProofs
namespace FermatProofs.S_Module_FaithfullyFlat_exists_ringHom_comp_algebraMap_eq_of_finiteType_of_isAlgClosed

set_option synthInstance.maxHeartbeats 800000

universe u

open TensorProduct

theorem _root_.Module.FaithfullyFlat.exists_ringHom_comp_algebraMap_eq_of_finiteType_of_isAlgClosed
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    [Module.FaithfullyFlat S S'] [Algebra.FiniteType S S']
    (k : Type u) [Field k] [IsAlgClosed k] (sk : S →+* k) :
    ∃ σ : S' →+* k, σ.comp (algebraMap S S') = sk := by
  classical
  let : Algebra S k := sk.toAlgebra
  have hsk : algebraMap S k = sk := rfl
  let B := k ⊗[S] S'
  have : Nontrivial B := Module.FaithfullyFlat.rTensor_nontrivial S S' k
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal B
  let : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType k B := inferInstance
  have : Algebra.FiniteType k (B ⧸ 𝔪) := inferInstance
  have : Module.Finite k (B ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ 𝔪)
  have : Algebra.IsAlgebraic k (B ⧸ 𝔪) := inferInstance
  have : Module.Free k (B ⧸ 𝔪) := Module.Free.of_divisionRing k (B ⧸ 𝔪)
  have : Module.Flat k (B ⧸ 𝔪) := inferInstance
  have : Module.IsTorsionFree k (B ⧸ 𝔪) := inferInstance
  let ψ : (B ⧸ 𝔪) →ₐ[k] k := IsAlgClosed.lift
  let σ : S' →+* k :=
    ψ.toRingHom.comp ((Ideal.Quotient.mk 𝔪).comp (Algebra.TensorProduct.includeRight (R := S) (A := k) (B := S')).toRingHom)
  refine ⟨σ, ?_⟩
  ext s
  have h1 : (Algebra.TensorProduct.includeRight (R := S) (A := k) (B := S')) (algebraMap S S' s) =
      algebraMap k B (sk s) := by
    show (1 : k) ⊗ₜ[S] (algebraMap S S' s) = algebraMap k (k ⊗[S] S') (sk s)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one (A := S') s, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
      mul_one, hsk]
  show ψ (Ideal.Quotient.mk 𝔪 ((Algebra.TensorProduct.includeRight (R := S) (A := k) (B := S')) (algebraMap S S' s))) = sk s
  rw [h1]
  exact ψ.commutes (sk s)
end S_Module_FaithfullyFlat_exists_ringHom_comp_algebraMap_eq_of_finiteType_of_isAlgClosed
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_eq_comp_of_memKernel_of_isOfType_of_isAlgClosed


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
p2m_open_scoped "BigOperators CategoryTheory.MonoidalCategory"

set_option maxHeartbeats 3200000 in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_eq_comp_of_memKernel_of_isOfType_of_isAlgClosed
    {g d n : ℕ} (δ : Fin g → ℕ) {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    (hu : PolarisedAbelianScheme.IsOfType δ u)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver t u.f)
    (hxK : ∀ y : SchemeHomOver t u.f, Polarisation.MemKernel u.f u.L u.pol t y →
      ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), y = x h)
    {L : Type} [Field L] (ψ : K →+* L)
    (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ψ) ≫ t) u.f)
    (hy : Polarisation.MemKernel u.f u.L u.pol (Spec.map (CommRingCat.ofHom ψ) ≫ t) y) :
    ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), y.1 = Spec.map (CommRingCat.ofHom ψ) ≫ (x h).1 := by
  classical
  obtain ⟨φ', rfl⟩ := Spec.map_surjective t
  obtain ⟨S', _, _, _, _, x', -, -, hmem⟩ := hu
  have : Algebra.FiniteType S S' := inferInstance
  obtain ⟨sk, hsk⟩ := Module.FaithfullyFlat.exists_ringHom_comp_algebraMap_eq_of_finiteType_of_isAlgClosed S' K φ'.hom

  have transp : ∀ {R : Type} [CommRing R] {t₁ t₂ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)} (e : t₁ = t₂)
      (z : SchemeHomOver t₁ u.f), Polarisation.MemKernel u.f u.L u.pol t₁ z →
        Polarisation.MemKernel u.f u.L u.pol t₂ ⟨z.1, e ▸ z.2⟩ := by
    intro R _ t₁ t₂ e z hz; subst e; exact hz

  let algL : Algebra S' L := (ψ.comp sk).toAlgebra
  have eL : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map φ' = Spec.map (CommRingCat.ofHom ((algebraMap S' L).comp (algebraMap S S'))) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_assoc, hsk, ← Spec.map_comp]
    rfl
  obtain ⟨m, r, hr, hloc⟩ := (hmem L ⟨y.1, eL ▸ y.2⟩).mp (transp eL y hy)
  have hj : ∃ j, r j ≠ 0 := by
    by_contra h0
    push Not at h0
    have hbot : Ideal.span (Set.range r) = ⊥ := Ideal.span_eq_bot.mpr (by rintro _ ⟨j, rfl⟩; exact h0 j)
    exact bot_ne_top (hbot.symm.trans hr)
  obtain ⟨j, hj⟩ := hj
  obtain ⟨h, hh⟩ := hloc j

  let gj : Localization.Away (r j) →+* L := IsLocalization.Away.lift (r j) (g := RingHom.id L) (isUnit_iff_ne_zero.mpr hj)
  have hgj : gj.comp (algebraMap L (Localization.Away (r j))) = RingHom.id L := IsLocalization.Away.lift_comp (r j) _
  have hyL : y.1 = Spec.map (CommRingCat.ofHom (algebraMap S' L)) ≫ (x' h).1 := by
    have := congrArg (fun q => Spec.map (CommRingCat.ofHom gj) ≫ q) hh
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at this
    rw [← RingHom.comp_assoc, hgj, RingHom.id_comp] at this
    simpa using this

  let algK : Algebra S' K := sk.toAlgebra
  let z₁ : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap S' K).comp (algebraMap S S')))) u.f :=
    ⟨Spec.map (CommRingCat.ofHom sk) ≫ (x' h).1, by
      rw [Category.assoc, (x' h).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩
  have hz₁ : Polarisation.MemKernel u.f u.L u.pol _ z₁ := by
    refine (hmem K z₁).mpr ⟨1, fun _ => 1, ?_, fun j => ⟨h, ?_⟩⟩
    · simp
    · show Spec.map _ ≫ (Spec.map (CommRingCat.ofHom sk) ≫ (x' h).1) = _
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have eK : Spec.map (CommRingCat.ofHom ((algebraMap S' K).comp (algebraMap S S'))) = Spec.map φ' := by
    rw [RingHom.algebraMap_toAlgebra, hsk]; rfl
  obtain ⟨h', hh'⟩ := hxK ⟨z₁.1, eK ▸ z₁.2⟩ (transp eK z₁ hz₁)
  have hzK : Spec.map (CommRingCat.ofHom sk) ≫ (x' h).1 = (x h').1 := congrArg Subtype.val hh'
  refine ⟨h', ?_⟩
  rw [hyL, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hzK]
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_eq_comp_of_memKernel_of_isOfType_of_isAlgClosed
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isAlgClosed_principalRoot_thetaPt_of_rootedSymmetricOfType


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
p2m_open_scoped "BigOperators CategoryTheory.MonoidalCategory"

noncomputable section

namespace ThetaPointFieldExtension

theorem injective_transport {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {ι : Type}
    {R R' : Type} [CommRing R] [CommRing R'] (tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (tR' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R') (hr : Spec.map (CommRingCat.ofHom ψ) ≫ tR = tR')
    (x : ι → SchemeHomOver tR f) (x' : ι → SchemeHomOver tR' f) (hx' : ∀ h, (x' h).1 = Spec.map (CommRingCat.ofHom ψ) ≫ (x h).1)
    [Epi (Spec.map (CommRingCat.ofHom ψ))] (hinj : Function.Injective x) : Function.Injective x' := by
  intro h h' e
  apply hinj
  apply Subtype.ext
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom ψ)), ← hx', ← hx', e]

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.PolarisedDescentProductIso (mul_val_congr')
theorem transport_comm {g d n : ℕ} {ι : Type}
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R R' : Type} [CommRing R] [CommRing R'] (tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (tR' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R')
    (hr : Spec.map (CommRingCat.ofHom ψ) ≫ tR = tR')
    (θ₀ : ι → ThetaPt u.f u.L u.pol tR) (θ : ThetaPt u.f u.L u.pol tR)
    (hcomm : ∀ (h : ι) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f tR)).obj u.pol, ⊤)),
      θ.act ((θ₀ h).act s) = (θ₀ h).act (θ.act s)) :
    ∃ (θL : ι → ThetaPt u.f u.L u.pol tR') (θ' : ThetaPt u.f u.L u.pol tR'),
      (∀ h, (θL h).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ (θ₀ h).pt.1) ∧
      (θ'.pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ (h : ι) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f tR')).obj u.pol, ⊤)),
        θ'.act ((θL h).act s) = (θL h).act (θ'.act s)) := by
  classical
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _ := by rw [CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by rw [hid]; infer_instance
  have hg : IsPullback (𝟙 u.A) u.f u.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hid, Category.id_comp, Category.comp_id]⟩
  have hmul : ∀ {T : Scheme.{0}} (t'' : T ⟶ Spec (CommRingCat.of S)) (a b : SchemeHomOver t'' u.f),
      (u.L.mul t'' a b).1 ≫ 𝟙 u.A =
        (u.L.mul (t'' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)))
          ⟨a.1 ≫ 𝟙 u.A, by rw [Category.assoc, hg.w, ← Category.assoc, a.2]⟩
          ⟨b.1 ≫ 𝟙 u.A, by rw [Category.assoc, hg.w, ← Category.assoc, b.2]⟩).1 := by
    intro T t'' a b
    rw [Category.comp_id]
    exact mul_val_congr' u.L (by rw [hid, Category.comp_id]) a b _ _ (Category.comp_id _).symm (Category.comp_id _).symm
  have hr' : Spec.map (CommRingCat.ofHom ψ) ≫ tR = tR' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by
    rw [hid, Category.comp_id]; exact hr
  let b : pullback u.f tR' ⟶ pullback u.f tR :=
    pullback.lift (pullback.fst u.f tR') (pullback.snd u.f tR' ≫ Spec.map (CommRingCat.ofHom ψ))
      (by rw [pullback.condition, Category.assoc, hr])
  have hb₁ : b ≫ pullback.fst u.f tR = pullback.fst u.f tR' ≫ 𝟙 u.A := by rw [pullback.lift_fst, Category.comp_id]
  have hb₂ : b ≫ pullback.snd u.f tR = pullback.snd u.f tR' ≫ Spec.map (CommRingCat.ofHom ψ) := pullback.lift_snd _ _ _
  let c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst u.f tR)).obj u.pol) ≅
      (Scheme.Modules.pullback (pullback.fst u.f tR')).obj u.pol :=
    (Scheme.Modules.pullbackComp b (pullback.fst u.f tR)).app u.pol ≪≫
      (Scheme.Modules.pullbackCongr (show b ≫ pullback.fst u.f tR = pullback.fst u.f tR' from pullback.lift_fst _ _ _)).app u.pol
  obtain ⟨β, hβpt, -, -, -⟩ :=
    AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (RingHom.id S) u.L u.L (𝟙 u.A) hg
      hmul u.pol u.pol tR tR' ψ hr' b hb₁ hb₂ c
  have hgrp : ∀ h, θ * θ₀ h = θ₀ h * θ := by
    intro h
    apply AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u
    · rw [ThetaPt.mul_pt, ThetaPt.mul_pt]; exact u.comm tR _ _
    · intro s; rw [ThetaPt.mul_act, ThetaPt.mul_act, hcomm]
  refine ⟨fun h => β (θ₀ h), β θ, fun h => ?_, ?_, ?_⟩
  · have := hβpt (θ₀ h); rw [Category.comp_id] at this; exact this
  · have := hβpt θ; rw [Category.comp_id] at this; exact this
  · intro h s
    rw [← ThetaPt.mul_act, ← ThetaPt.mul_act, ← map_mul, ← map_mul, hgrp]

end ThetaPointFieldExtension

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_isAlgClosed_principalRoot_thetaPt_of_rootedSymmetricOfType
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver t u.f)
    (hx0 : x 0 = u.L.one t) (hx : ∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (h + h') = u.L.mul t (x h) (x h'))
    (hxinj : Function.Injective x)
    (hxK : ∀ y : SchemeHomOver t u.f, Polarisation.MemKernel u.f u.L u.pol t y → ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), y = x h)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ h, (θ₀ h).pt = x h)
    (θ : ThetaPt u.f u.L u.pol t)
    (hcomm : ∀ (h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)),
      θ.act ((θ₀ h).act s) = (θ₀ h).act (θ.act s)) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (ψ : K →+* L), Epi (Spec.map (CommRingCat.ofHom ψ)) ∧
    ∃ (L' : RelativeGroupLaw L (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t)))
      (_ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of L)) (P Q : SchemeHomOver t' (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))),
        (L'.mul t' P Q).1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) =
          (u.L.mul (t' ≫ (Spec.map (CommRingCat.ofHom ψ) ≫ t))
            ⟨P.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t), by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t), by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1)
      (𝓛₀ : (pullback u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t)).Modules) (a b : ℕ),
      1 ≤ a + b ∧ Scheme.Modules.IsInvertible 𝓛₀ ∧
      Polarisation.KernelTrivial (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t)) L' 𝓛₀ ∧
      Polarisation.LocIsoOnBase (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))
        ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj u.pol)
        (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t)) L')).obj 𝓛₀) b) ∧
    ∃ (xL : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom ψ) ≫ t) u.f)
      (θL : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom ψ) ≫ t)) (θ' : ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom ψ) ≫ t)),
      (∀ h, (xL h).1 = Spec.map (CommRingCat.ofHom ψ) ≫ (x h).1) ∧
      xL 0 = u.L.one _ ∧ (∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), xL (h + h') = u.L.mul _ (xL h) (xL h')) ∧ Function.Injective xL ∧
      (∀ y : SchemeHomOver (Spec.map (CommRingCat.ofHom ψ) ≫ t) u.f, Polarisation.MemKernel u.f u.L u.pol _ y → ∃ h, y = xL h) ∧
      (∀ h, (θL h).pt = xL h) ∧ (θ'.pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ (h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj u.pol, ⊤)), θ'.act ((θL h).act s) = (θL h).act (θ'.act s)) := by
  classical
  obtain ⟨-, hoft, hroot⟩ := hu
  obtain ⟨S', instS', instAlg, hff, hrootS'⟩ := hroot

  have ht : Spec.map (Spec.preimage t) = t := Spec.map_preimage t

  obtain ⟨L, instL, instAlgClosed₂, ψ, σ, hσ⟩ :=
    Module.FaithfullyFlat.exists_ringHom_isAlgClosed_comp_algebraMap_eq S' K (Spec.preimage t).hom
  have hepi : Epi (Spec.map (CommRingCat.ofHom ψ)) := FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isClosed_setOf_forall_comp_eq_comp.EqualizerClosedLocus.epi_specMap_of_field ψ

  have htR : Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) =
      Spec.map (CommRingCat.ofHom ψ) ≫ t := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hσ, CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, ht]
  obtain ⟨LR, hLR, 𝓛₀, a, b, hab, hinv, hker, hloc⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_principalRoot_over_of_ringHom_of_forall_exists_principalRoot u S' hrootS'
      σ (Spec.map (CommRingCat.ofHom ψ) ≫ t) htR

  obtain ⟨θL, θ', hθLpt, hθ'pt, hcommL⟩ :=
    ThetaPointFieldExtension.transport_comm u t (Spec.map (CommRingCat.ofHom ψ) ≫ t) ψ rfl θ₀ θ hcomm
  refine ⟨L, instL, instAlgClosed₂, ψ, hepi, LR, hLR, 𝓛₀, a, b, hab, hinv, hker, hloc,
    fun h => schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ)) rfl (x h), θL, θ', fun h => rfl, ?_, ?_, ?_, ?_, ?_, hθ'pt, hcommL⟩
  · change schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ)) rfl (x 0) = _
    rw [hx0]; exact u.L.one_natural _ _ _ rfl
  · intro h h'
    change schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ)) rfl (x (h + h')) =
      u.L.mul _ (schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ)) rfl (x h))
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom ψ)) rfl (x h'))
    rw [hx]; exact u.L.mul_natural _ _ _ rfl _ _
  · exact ThetaPointFieldExtension.injective_transport t _ ψ rfl x _ (fun h => rfl) hxinj
  · intro y hy
    obtain ⟨h, hh⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_eq_comp_of_memKernel_of_isOfType_of_isAlgClosed δ u hoft
      t x hxK ψ y hy
    exact ⟨h, Subtype.ext hh⟩
  · intro h
    apply Subtype.ext
    rw [hθLpt h, hθ₀ h]
    rfl

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isAlgClosed_principalRoot_thetaPt_of_rootedSymmetricOfType
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_eq_zero_of_forall_isLevelPairingValue_one_of_forall_nonempty_iso_imp


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm

theorem _root_.AlgebraicGeometry.RiemannForm.eq_zero_of_forall_isLevelPairingValue_one_of_forall_nonempty_iso_imp
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (hK : ∀ Q : L.AlgPoints hc k,
      Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛₀ ≅ 𝓛₀) → Q = 0)
    (n : ℕ) (hn : (n : k) ≠ 0) (Q : L.AlgPoints hc k) (hQ : n • Q = 0)
    (h : ∀ P : L.AlgPoints hc k, n • P = 0 →
      IsLevelPairingValue f L 𝓛₀ n (RelativeGroupLaw.AlgPoints.toPoint P) (RelativeGroupLaw.AlgPoints.toPoint Q) 1) :
    Q = 0 :=
  hK Q ((AlgebraicGeometry.RiemannForm.forall_isLevelPairingValue_one_iff_nonempty_pullback_translation_iso
    k f L hc hA 𝓛₀ h𝓛₀ g hdim n hn Q hQ).mp h)
end S_AlgebraicGeometry_RiemannForm_eq_zero_of_forall_isLevelPairingValue_one_of_forall_nonempty_iso_imp
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_bijective_thetaGroup_antiHom_of_compatible


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped commutatorElement

namespace ThetaGroupAntiHom

open TopologicalSpace Opposite

variable {X : Scheme.{0}} (M : X.Modules)

open FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_monoidHom_pt_comp_eq_act_eq_of_isPullback.AlgebraicGeometry.Scheme.Modules.fibration (actOf)
theorem actOf_reflIso_trans (e : X ≅ X) (h : e.hom = 𝟙 X) (α : M ≅ M) (s : Γ(M, ⊤)) :
    actOf M e.hom (Scheme.Modules.fibration.reflIso M e h ≪≫ α) s = α.hom.app ⊤ s :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_ofScalar_act.AlgebraicGeometry.Scheme.Modules.fibration.actOf_reflIso_trans M e h α s

theorem actOf_reflIso (e : X ≅ X) (h : e.hom = 𝟙 X) (s : Γ(M, ⊤)) :
    actOf M e.hom (Scheme.Modules.fibration.reflIso M e h) s = s :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_one_act.AlgebraicGeometry.Scheme.Modules.fibration.actOf_reflIso M e h s

theorem eq_smul_actOf_of_unitReading_app_eq_smul (e : X ≅ X) (φ : (Scheme.Modules.pullback e.hom).obj M ≅ M)
    (h : (Scheme.Modules.fibration.autOfIso M e φ).hom.base = 𝟙 X) (r : Γ(X, ⊤))
    (hr : ∀ (U : X.Opens) (x : Γ(M, U)),
      (RiemannForm.thetaGroup.unitReading M h).app U x = Scheme.Modules.topRes r U • x)
    (s : Γ(M, ⊤)) : s = r • actOf M e.hom φ s := by
  have h1 := hr ⊤ (actOf M e.hom φ s)
  rw [Scheme.Modules.topRes_top] at h1
  have h2 : (RiemannForm.thetaGroup.unitReading M h).app ⊤ (actOf M e.hom φ s) = s := by
    change (φ.hom ≫ (φ.inv ≫ (Scheme.Modules.fibration.reflIso M e h).hom)).app ⊤
      (Scheme.Modules.pullbackLocalSection e.hom s : Γ((Scheme.Modules.pullback e.hom).obj M, ⊤)) = s
    rw [Iso.hom_inv_id_assoc]
    exact actOf_reflIso M e h s
  exact h2.symm.trans h1

end ThetaGroupAntiHom

namespace B0Fib

p2m_open "CategoryTheory.Pseudofunctor.CoGrothendieck"

theorem isSplitMono_of_comp_eq {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (r : Y ⟶ Z) (i : X ⟶ Z) (hi : IsIso i)
    (h : f ≫ r = i) : IsSplitMono f :=
  IsSplitMono.mk' ⟨r ≫ inv i, by rw [← Category.assoc, h, IsIso.hom_inv_id]⟩

theorem isIso_of_comp_eq {C : Type*} [Category C] {X Y Z : C} (f : X ⟶ Y) (r : Y ⟶ Z) (i : X ⟶ Z) (hi : IsIso i) (hr : Mono r)
    (h : f ≫ r = i) : IsIso f := by
  have h1 : f ≫ (r ≫ inv i) = 𝟙 _ := by rw [← Category.assoc, h, IsIso.hom_inv_id]
  have : Mono (r ≫ inv i) := mono_comp _ _
  have h2 : (r ≫ inv i) ≫ f = 𝟙 _ := by
    rw [← cancel_mono (r ≫ inv i), Category.assoc, h1, Category.comp_id, Category.id_comp]
  exact ⟨⟨r ≫ inv i, h1, h2⟩⟩

theorem isIso_mapId_inv_app (X : Pseudofunctor.CoGrothendieck Scheme.Modules.fibration) :
    IsIso ((Scheme.Modules.fibration.mapId ⟨Opposite.op X.base⟩).inv.toNatTrans.app X.fiber) := by
  refine ⟨⟨(Scheme.Modules.fibration.mapId ⟨Opposite.op X.base⟩).hom.toNatTrans.app X.fiber, ?_, ?_⟩⟩
  · rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  · rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app]

theorem mono_mapComp_inv_app {X Y Z : Pseudofunctor.CoGrothendieck Scheme.Modules.fibration} (a : X ⟶ Y) (b : Y ⟶ Z) :
    IsIso ((Scheme.Modules.fibration.mapComp b.base.op.toLoc a.base.op.toLoc).inv.toNatTrans.app Z.fiber) := by
  refine ⟨⟨(Scheme.Modules.fibration.mapComp b.base.op.toLoc a.base.op.toLoc).hom.toNatTrans.app Z.fiber, ?_, ?_⟩⟩
  · rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  · rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app]

theorem isSplitMono_fiber {X Y : Pseudofunctor.CoGrothendieck Scheme.Modules.fibration} (g : X ≅ Y) :
    IsSplitMono g.hom.fiber := by
  have e1 := Hom.congr g.hom_inv_id
  simp only [categoryStruct_comp_fiber, categoryStruct_id_fiber] at e1
  obtain ⟨p, e1'⟩ : ∃ p : (Scheme.Modules.fibration.map (Hom.base (𝟙 X)).op.toLoc).toFunctor.obj X.fiber =
      (Scheme.Modules.fibration.map (g.inv.base.op.toLoc ≫ g.hom.base.op.toLoc)).toFunctor.obj X.fiber,
      g.hom.fiber ≫ (Scheme.Modules.fibration.map g.hom.base.op.toLoc).toFunctor.map g.inv.fiber ≫
        (Scheme.Modules.fibration.mapComp g.inv.base.op.toLoc g.hom.base.op.toLoc).inv.toNatTrans.app X.fiber =
      (Scheme.Modules.fibration.mapId ⟨Opposite.op X.base⟩).inv.toNatTrans.app X.fiber ≫ eqToHom p := ⟨_, e1⟩
  refine isSplitMono_of_comp_eq _ _ _ ?_ e1'
  exact IsIso.comp_isIso' (isIso_mapId_inv_app X) (Iso.isIso_hom (eqToIso p))

theorem isIso_fiber {X Y : Pseudofunctor.CoGrothendieck Scheme.Modules.fibration} (g : X ≅ Y) :
    IsIso g.hom.fiber := by
  have e1 := Hom.congr g.hom_inv_id
  simp only [categoryStruct_comp_fiber, categoryStruct_id_fiber] at e1
  have : IsSplitMono g.inv.fiber := isSplitMono_fiber g.symm
  have m1 : Mono ((Scheme.Modules.fibration.map g.hom.base.op.toLoc).toFunctor.map g.inv.fiber) := inferInstance
  have m2 : Mono ((Scheme.Modules.fibration.mapComp g.inv.base.op.toLoc g.hom.base.op.toLoc).inv.toNatTrans.app X.fiber) :=
    @IsIso.mono_of_iso _ _ _ _ _ (mono_mapComp_inv_app g.hom g.inv)
  obtain ⟨p, e1'⟩ : ∃ p : (Scheme.Modules.fibration.map (Hom.base (𝟙 X)).op.toLoc).toFunctor.obj X.fiber =
      (Scheme.Modules.fibration.map (g.inv.base.op.toLoc ≫ g.hom.base.op.toLoc)).toFunctor.obj X.fiber,
      g.hom.fiber ≫ (Scheme.Modules.fibration.map g.hom.base.op.toLoc).toFunctor.map g.inv.fiber ≫
        (Scheme.Modules.fibration.mapComp g.inv.base.op.toLoc g.hom.base.op.toLoc).inv.toNatTrans.app X.fiber =
      (Scheme.Modules.fibration.mapId ⟨Opposite.op X.base⟩).inv.toNatTrans.app X.fiber ≫ eqToHom p := ⟨_, e1⟩
  refine isIso_of_comp_eq _ _ _ ?_ (mono_comp' m1 m2) e1'
  exact IsIso.comp_isIso' (isIso_mapId_inv_app X) (Iso.isIso_hom (eqToIso p))

end B0Fib

namespace B0

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (𝓛 : A.Modules) {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
  (L' : RelativeGroupLaw K (pullback.snd f t)) (hc' : L'.IsCommutative)

def Compat : Prop :=
  ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst f t =
        (L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1

noncomputable abbrev MK : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛

abbrev TG : Type _ := RiemannForm.thetaGroup (pullback.snd f t) L' hc' (MK f 𝓛 t)

noncomputable def ptK (x : SchemeHomOver t f) : RiemannForm.Pt (pullback.snd f t) :=
  ⟨pullback.lift x.1 (𝟙 _) (by rw [Category.id_comp]; exact x.2),
    by rw [pullback.lift_snd, RiemannForm.specMap_algebraMap_self]⟩

@[scoped simp] theorem baseChangePoint_coe (x : SchemeHomOver t f) :
    (ptK f t x).1 = pullback.lift x.1 (𝟙 _) (by rw [Category.id_comp]; exact x.2) := rfl

theorem baseChangePoint_fst (x : SchemeHomOver t f) : (ptK f t x).1 ≫ pullback.fst f t = x.1 := pullback.lift_fst _ _ _

theorem baseChangePoint_snd (x : SchemeHomOver t f) : (ptK f t x).1 ≫ pullback.snd f t = 𝟙 _ := pullback.lift_snd _ _ _

theorem translate_eq_translation (hL' : Compat f L t L') (x : SchemeHomOver t f) :
    Polarisation.translate f L t x = RiemannForm.translation (pullback.snd f t) L' (ptK f t x) := by
  apply pullback.hom_ext
  · rw [translate_fst]
    unfold RiemannForm.translation
    rw [hL']
    have h1 : (⟨(RelativeGroupLaw.idPoint (f := pullback.snd f t)).1 ≫ pullback.fst f t, by
          rw [Category.assoc, pullback.condition, ← Category.assoc, (RelativeGroupLaw.idPoint (f := pullback.snd f t)).2]⟩ :
          SchemeHomOver (pullback.snd f t ≫ t) f) = prPt f t := by
      apply Subtype.ext
      show (RelativeGroupLaw.idPoint (f := pullback.snd f t)).1 ≫ pullback.fst f t = pullback.fst f t
      exact Category.id_comp _
    have h2 : (⟨(RiemannForm.constPt (pullback.snd f t) (ptK f t x)).1 ≫ pullback.fst f t, by
          rw [Category.assoc, pullback.condition, ← Category.assoc, (RiemannForm.constPt (pullback.snd f t) (ptK f t x)).2]⟩ :
          SchemeHomOver (pullback.snd f t ≫ t) f) = constPtR f t x := by
      apply Subtype.ext
      show (pullback.snd f t ≫ (ptK f t x).1) ≫ pullback.fst f t = (constPtR f t x).1
      rw [constPtR_coe, Category.assoc, baseChangePoint_fst]
    rw [h1, h2]
  · rw [translate_snd]
    exact (L'.mul (pullback.snd f t) RelativeGroupLaw.idPoint (RiemannForm.constPt (pullback.snd f t) (ptK f t x))).2.symm

noncomputable def Φ (hL' : Compat f L t L') (θ : ThetaPt f L 𝓛 t) : TG f 𝓛 t L' hc' :=
  ⟨(ThetaPt.toAut θ, Multiplicative.ofAdd (RelativeGroupLaw.AlgPoints.ofPoint (ptK f t θ.pt))), by
    show (ThetaPt.toAut θ).hom.base = RiemannForm.translation (pullback.snd f t) L'
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (Multiplicative.ofAdd
        (RelativeGroupLaw.AlgPoints.ofPoint (L := L') (hc := hc') (ptK f t θ.pt)))))
    rw [toAdd_ofAdd, RelativeGroupLaw.AlgPoints.toPoint_ofPoint, ← translate_eq_translation f L t L' hL']
    exact Scheme.Modules.fibration.autOfIso_hom_base _ _ _⟩

variable (hL' : Compat f L t L')

theorem Φ_fst (θ : ThetaPt f L 𝓛 t) : (Φ f L 𝓛 t L' hc' hL' θ).1.1 = ThetaPt.toAut θ := rfl

theorem clause_pt (θ : ThetaPt f L 𝓛 t) :
    (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd
      (RiemannForm.thetaGroup.pt (pullback.snd f t) L' hc' _ (Φ f L 𝓛 t L' hc' hL' θ)))).1 ≫
        pullback.fst f t = θ.pt.1 :=
  baseChangePoint_fst f t θ.pt

theorem clause_mul (θ θ' : ThetaPt f L 𝓛 t) :
    Φ f L 𝓛 t L' hc' hL' (θ * θ') = Φ f L 𝓛 t L' hc' hL' θ' * Φ f L 𝓛 t L' hc' hL' θ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show ThetaPt.toAut (θ * θ') = ThetaPt.toAut θ' * ThetaPt.toAut θ
    rw [ThetaPt.toAut_mul, Aut.Aut_mul_def]
  · show Multiplicative.ofAdd (RelativeGroupLaw.AlgPoints.ofPoint (L := L') (hc := hc') (ptK f t (θ * θ').pt)) =
      Multiplicative.ofAdd (RelativeGroupLaw.AlgPoints.ofPoint (L := L') (hc := hc') (ptK f t θ'.pt)) *
      Multiplicative.ofAdd (RelativeGroupLaw.AlgPoints.ofPoint (L := L') (hc := hc') (ptK f t θ.pt))
    rw [← ofAdd_add]
    congr 1
    apply RelativeGroupLaw.AlgPoints.toPoint_injective
    rw [RelativeGroupLaw.AlgPoints.toPoint_ofPoint, RelativeGroupLaw.AlgPoints.toPoint_add,
      RelativeGroupLaw.AlgPoints.toPoint_ofPoint, RelativeGroupLaw.AlgPoints.toPoint_ofPoint]

    rw [hc']
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [hL', baseChangePoint_fst]
      show (L.mul t θ.pt θ'.pt).1 = _
      have key : ∀ {t₁ t₂ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
          (a b : SchemeHomOver t₁ f) (a' b' : SchemeHomOver t₂ f), a.1 = a'.1 → b.1 = b'.1 →
          (L.mul t₁ a b).1 = (L.mul t₂ a' b').1 := by
        intro t₁ t₂ h a b a' b' ha hb; subst h; cases Subtype.ext ha; cases Subtype.ext hb; rfl
      refine key ?_ _ _ _ _ (baseChangePoint_fst f t θ.pt).symm (baseChangePoint_fst f t θ'.pt).symm
      rw [RiemannForm.specMap_algebraMap_self, Category.id_comp]
    · rw [baseChangePoint_snd, (L'.mul _ (ptK f t θ.pt) (ptK f t θ'.pt)).2, RiemannForm.specMap_algebraMap_self]

theorem clause_one : Φ f L 𝓛 t L' hc' hL' 1 = 1 := by
  have h := clause_mul f L 𝓛 t L' hc' hL' 1 1
  rw [mul_one] at h

  exact (mul_eq_left.mp h.symm)

theorem Φ_injective : Function.Injective (Φ f L 𝓛 t L' hc' hL') := by
  intro θ θ' h
  apply ThetaPt.toGrp_injective
  refine Prod.ext ?_ ?_
  · show MulOpposite.op (ThetaPt.toAut θ) = MulOpposite.op (ThetaPt.toAut θ')
    rw [← Φ_fst f L 𝓛 t L' hc' hL' θ, ← Φ_fst f L 𝓛 t L' hc' hL' θ', h]
  · have e1 := clause_pt f L 𝓛 t L' hc' hL' θ
    have e2 := clause_pt f L 𝓛 t L' hc' hL' θ'
    rw [h] at e1
    exact Subtype.ext (e1.symm.trans e2)

noncomputable def ofBaseChangePoint (P : RiemannForm.Pt (pullback.snd f t)) : SchemeHomOver t f :=
  ⟨P.1 ≫ pullback.fst f t, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, P.2, RiemannForm.specMap_algebraMap_self,
      Category.id_comp]⟩

theorem baseChangePoint_ofBaseChangePoint (P : RiemannForm.Pt (pullback.snd f t)) : ptK f t (ofBaseChangePoint f t P) = P := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [baseChangePoint_fst]; rfl
  · rw [baseChangePoint_snd, P.2, RiemannForm.specMap_algebraMap_self]

theorem Φ_surjective : Function.Surjective (Φ f L 𝓛 t L' hc' hL') := by
  rintro ⟨⟨a, m⟩, ha⟩
  change a.hom.base = RiemannForm.translation (pullback.snd f t) L'
    (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd m)) at ha
  set P : RiemannForm.Pt (pullback.snd f t) := RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd m) with hP
  have hb : translate f L t (ofBaseChangePoint f t P) = a.hom.base := by
    rw [translate_eq_translation f L t L' hL', baseChangePoint_ofBaseChangePoint, ha]
  have hI : IsIso a.hom.fiber := B0Fib.isIso_fiber a
  let e : MK f 𝓛 t ≅ (Scheme.Modules.pullback a.hom.base).obj (MK f 𝓛 t) := @asIso _ _ _ _ a.hom.fiber hI
  let ψ : (Scheme.Modules.pullback (translate f L t (ofBaseChangePoint f t P))).obj (MK f 𝓛 t) ≅ MK f 𝓛 t :=
    (Scheme.Modules.pullbackCongr hb).app _ ≪≫ e.symm
  refine ⟨⟨ofBaseChangePoint f t P, ψ⟩, ?_⟩
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · show ThetaPt.toAut (⟨ofBaseChangePoint f t P, ψ⟩ : ThetaPt f L 𝓛 t) = a
    apply Iso.ext
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
    show ψ.inv = a.hom.fiber ≫ eqToHom _
    simp only [ψ, e, Iso.trans_inv, Iso.symm_inv, asIso_hom, Iso.app_inv,
      Scheme.Modules.fibration.pullbackCongr_inv_app_eq_eqToHom]
    rfl
  · show Multiplicative.ofAdd (RelativeGroupLaw.AlgPoints.ofPoint (L := L') (hc := hc') (ptK f t (ofBaseChangePoint f t P))) = m
    rw [baseChangePoint_ofBaseChangePoint]
    rfl

theorem eq_smul_act_of_isScalarElement (κ : ThetaPt f L 𝓛 t) (c : K)
    (h : RiemannForm.thetaGroup.IsScalarElement (pullback.snd f t) L' hc' _ (Φ f L 𝓛 t L' hc' hL' κ) c)
    (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    s = baseScalar f t c • κ.act s := by
  obtain ⟨hpt, hcs⟩ := h

  exact ThetaGroupAntiHom.eq_smul_actOf_of_unitReading_app_eq_smul _ (translateIso f L t κ.pt) κ.iso
    (RiemannForm.thetaGroup.base_eq_id_of_pt_eq_one (pullback.snd f t) L' hc' _ _ hpt) (baseScalar f t c) hcs s

theorem Φ_inv (θ : ThetaPt f L 𝓛 t) : Φ f L 𝓛 t L' hc' hL' θ⁻¹ = (Φ f L 𝓛 t L' hc' hL' θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← clause_mul, mul_inv_cancel, clause_one]

theorem commutator_Φ (θ θ' : ThetaPt f L 𝓛 t) :
    ⁅Φ f L 𝓛 t L' hc' hL' θ, Φ f L 𝓛 t L' hc' hL' θ'⁆ = Φ f L 𝓛 t L' hc' hL' (θ'⁻¹ * θ⁻¹ * θ' * θ) := by
  rw [commutatorElement_def, clause_mul, clause_mul, clause_mul, Φ_inv, Φ_inv, mul_assoc, mul_assoc]

theorem clause_comm (θ θ' : ThetaPt f L 𝓛 t) (c : K)
    (h : RiemannForm.thetaGroup.IsScalarElement (pullback.snd f t) L' hc' _
      ⁅Φ f L 𝓛 t L' hc' hL' θ, Φ f L 𝓛 t L' hc' hL' θ'⁆ c)
    (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ.act (θ'.act s) = baseScalar f t c • θ'.act (θ.act s) := by
  rw [commutator_Φ] at h
  have hκ := eq_smul_act_of_isScalarElement f L 𝓛 t L' hc' hL' (θ'⁻¹ * θ⁻¹ * θ' * θ) c h s
  have hgrp : θ * θ' * (θ'⁻¹ * θ⁻¹ * θ' * θ) = θ' * θ := by group
  conv_lhs => rw [hκ]
  rw [← ThetaPt.mul_act θ θ', (ThetaPt.act_add_and_act_baseScalar_smul f L 𝓛 t (θ * θ')).2,
    ← ThetaPt.mul_act, hgrp, ThetaPt.mul_act]

theorem unitReading_ofUnit_eq_homothety (u : Γ(pullback f t, ⊤)ˣ)
    (h : (ThetaPt.toAut (ThetaPt.ofUnit u : ThetaPt f L 𝓛 t)).hom.base = 𝟙 _) :
    RiemannForm.thetaGroup.unitReading (MK f 𝓛 t) h =
      Scheme.Modules.homothety (MK f 𝓛 t) ((u⁻¹ : Γ(pullback f t, ⊤)ˣ) : Γ(pullback f t, ⊤)) := by
  change (ThetaPt.ofUnit u : ThetaPt f L 𝓛 t).iso.inv ≫
      (Scheme.Modules.fibration.reflIso (MK f 𝓛 t) (translateIso f L t (L.one t)) h).hom = _
  rw [ThetaPt.ofUnit_iso]
  change ((Scheme.Modules.fibration.reflIso (MK f 𝓛 t) (translateIso f L t (L.one t)) (translate_one f L t)) ≪≫
      Scheme.Modules.homothetyIso _ u).inv ≫
      (Scheme.Modules.fibration.reflIso (MK f 𝓛 t) (translateIso f L t (L.one t)) h).hom = _
  rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem clause_scalar (c : Kˣ) :
    RiemannForm.thetaGroup.IsScalarElement (pullback.snd f t) L' hc' _
      (Φ f L 𝓛 t L' hc' hL' (ThetaPt.ofScalar c)) ((c⁻¹ : Kˣ) : K) := by
  have hpt : RiemannForm.thetaGroup.pt (pullback.snd f t) L' hc' _ (Φ f L 𝓛 t L' hc' hL' (ThetaPt.ofScalar c)) = 1 := by
    have e : RiemannForm.thetaGroup.pt (pullback.snd f t) L' hc' _ (Φ f L 𝓛 t L' hc' hL' (ThetaPt.ofScalar c)) =
        RiemannForm.thetaGroup.pt (pullback.snd f t) L' hc' _ (Φ f L 𝓛 t L' hc' hL' 1) := rfl
    rw [e, clause_one, map_one]
  refine ⟨hpt, ?_⟩
  intro U x
  have hu : RiemannForm.thetaGroup.unitReading _
      (RiemannForm.thetaGroup.base_eq_id_of_pt_eq_one (pullback.snd f t) L' hc' _
        (Φ f L 𝓛 t L' hc' hL' (ThetaPt.ofScalar c)) hpt) =
      Scheme.Modules.homothety _ ((((Units.map (baseScalarHom f t).toMonoidHom c)⁻¹ : Γ(pullback f t, ⊤)ˣ)) :
        Γ(pullback f t, ⊤)) :=
    unitReading_ofUnit_eq_homothety f L 𝓛 t (Units.map (baseScalarHom f t).toMonoidHom c) _
  have hcoe : ((((Units.map (baseScalarHom f t).toMonoidHom c)⁻¹ : Γ(pullback f t, ⊤)ˣ)) : Γ(pullback f t, ⊤)) =
      baseScalar f t ((c⁻¹ : Kˣ) : K) := by
    rw [← map_inv, Units.coe_map]; rfl
  rw [hu, Scheme.Modules.homothety_app, hcoe]
  rfl

end B0
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_bijective_thetaGroup_antiHom_of_compatible.B0"

theorem _root_.AlgebraicGeometry.Polarisation.ThetaPt.exists_bijective_thetaGroup_antiHom_of_compatible
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules)
    {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
    (L' : RelativeGroupLaw K (pullback.snd f t)) (hc' : L'.IsCommutative)
    (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst f t =
        (L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1) :
    ∃ Φ : ThetaPt f L 𝓛 t →
        RiemannForm.thetaGroup (pullback.snd f t) L' hc'
          ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛),
      Function.Bijective Φ ∧ Φ 1 = 1 ∧ (∀ θ θ' : ThetaPt f L 𝓛 t, Φ (θ * θ') = Φ θ' * Φ θ) ∧
      (∀ θ : ThetaPt f L 𝓛 t,
        (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd
          (RiemannForm.thetaGroup.pt (pullback.snd f t) L' hc' _ (Φ θ)))).1 ≫
            pullback.fst f t = θ.pt.1) ∧
      (∀ (θ θ' : ThetaPt f L 𝓛 t) (c : K),
        RiemannForm.thetaGroup.IsScalarElement (pullback.snd f t) L' hc' _ ⁅Φ θ, Φ θ'⁆ c →
          ∀ s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤),
            θ.act (θ'.act s) = baseScalar f t c • θ'.act (θ.act s)) ∧
      (∀ c : Kˣ, RiemannForm.thetaGroup.IsScalarElement (pullback.snd f t) L' hc' _
          (Φ (ThetaPt.ofScalar c)) ((c⁻¹ : Kˣ) : K)) :=
  ⟨B0.Φ f L 𝓛 t L' hc' hL',
    ⟨B0.Φ_injective f L 𝓛 t L' hc' hL', B0.Φ_surjective f L 𝓛 t L' hc' hL'⟩,
    B0.clause_one f L 𝓛 t L' hc' hL', B0.clause_mul f L 𝓛 t L' hc' hL', B0.clause_pt f L 𝓛 t L' hc' hL',
    B0.clause_comm f L 𝓛 t L' hc' hL', B0.clause_scalar f L 𝓛 t L' hc' hL'⟩
end S_AlgebraicGeometry_Polarisation_ThetaPt_exists_bijective_thetaGroup_antiHom_of_compatible
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_comp_fst_eq_and_memKernel_pullback_iff_memKernel_comp_fst

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace KernelMembershipPullback

theorem memKernel_congr_base {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (𝓛 : A.Modules) {R : Type} [CommRing R]
    {t₁ t₂ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂) (y : SchemeHomOver t₁ f)
    (hy : y.1 ≫ f = t₂) :
    Polarisation.MemKernel f L 𝓛 t₁ y ↔ Polarisation.MemKernel f L 𝓛 t₂ ⟨y.1, hy⟩ := by
  subst h; rfl

theorem specMap_algebraMap_self' (K : Type) [CommRing K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

end KernelMembershipPullback

open KernelMembershipPullback in
theorem _root_.AlgebraicGeometry.Polarisation.exists_comp_fst_eq_and_memKernel_pullback_iff_memKernel_comp_fst
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    {K : Type} [CommRing K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
    (L' : RelativeGroupLaw K (pullback.snd f t))
    (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst f t =
        (L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1) :
    (∀ y : SchemeHomOver t f,
      ∃ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K))) (pullback.snd f t), Q.1 ≫ pullback.fst f t = y.1) ∧
    ∀ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K))) (pullback.snd f t),
      Polarisation.MemKernel (pullback.snd f t) L' ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛)
          (Spec.map (CommRingCat.ofHom (algebraMap K K))) Q ↔
        Polarisation.MemKernel f L 𝓛 t
          ⟨Q.1 ≫ pullback.fst f t, by
            rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2, Algebra.algebraMap_self, CommRingCat.ofHom_id,
              Spec.map_id, Category.id_comp]⟩ := by
  have hι : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K)) := specMap_algebraMap_self' K
  refine ⟨fun y => ?_, fun Q => ?_⟩
  ·
    refine ⟨⟨pullback.lift y.1 (𝟙 _) (by rw [y.2, Category.id_comp]), ?_⟩, pullback.lift_fst _ _ _⟩
    rw [pullback.lift_snd, hι]
  ·
    obtain ⟨φ₀, rfl⟩ : ∃ φ₀ : S →+* K, Spec.map (CommRingCat.ofHom φ₀) = t :=
      ⟨(Spec.preimage t).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
    rw [AlgebraicGeometry.Polarisation.memKernel_iff_memKernel_comp_of_isPullback φ₀
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom φ₀))) L L' (fun t' P Q => hL' _ t' P Q) 𝓛 h𝓛
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ₀)))).obj 𝓛) (Iso.refl _)
      (Spec.map (CommRingCat.ofHom (algebraMap K K))) Q]
    exact memKernel_congr_base f L 𝓛 (by rw [hι, Category.id_comp]) _ _
end S_AlgebraicGeometry_Polarisation_exists_comp_fst_eq_and_memKernel_pullback_iff_memKernel_comp_fst
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_thetaPt_pt_eq_one_of_forall_act_comm_of_principalRoot_of_ne_zero


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
p2m_open_scoped "BigOperators CategoryTheory.MonoidalCategory commutatorElement"

namespace ThetaGroupFibreIso
set_option backward.isDefEq.respectTransparency false

variable {A : Scheme.{0}}

variable {M : A.Modules}

open FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_exists_mulEquiv_pt_eq_and_isScalarElt_iff_of_iso.ThetaGroupIsoTransport (fib_mapComp_inv_app fib_mapId_inv_app)
theorem fiber_comp_eq_of_comp_eq_id (u v : RiemannForm.modulePair (A := A) M ⟶ RiemannForm.modulePair (A := A) M)
    (h : u ≫ v = 𝟙 _) :
    ∃ (Y : M ⟶ (Scheme.Modules.pullback (u.base ≫ v.base)).obj M) (_ : IsIso Y),
      u.fiber ≫ (Scheme.Modules.pullback u.base).map v.fiber ≫ (Scheme.Modules.pullbackComp u.base v.base).hom.app M = Y := by
  have e := Pseudofunctor.CoGrothendieck.Hom.congr h
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    RiemannForm.modulePair_base, RiemannForm.modulePair_fiber, Scheme.Modules.fibration_map_toFunctor,
    fib_mapComp_inv_app, fib_mapId_inv_app] at e
  exact ⟨_, by infer_instance, e⟩

theorem isIso_fiber (g : RiemannForm.modulePair (A := A) M ≅ RiemannForm.modulePair (A := A) M) : IsIso g.hom.fiber := by
  obtain ⟨Y, hY, e1⟩ := fiber_comp_eq_of_comp_eq_id g.hom g.inv g.hom_inv_id
  obtain ⟨Y', hY', e2⟩ := fiber_comp_eq_of_comp_eq_id g.inv g.hom g.inv_hom_id

  set ρ : (Scheme.Modules.pullback g.hom.base).obj M ⟶ M :=
    ((Scheme.Modules.pullback g.hom.base).map g.inv.fiber ≫ (Scheme.Modules.pullbackComp g.hom.base g.inv.base).hom.app M) ≫
      inv Y with hρ
  have hsec : g.hom.fiber ≫ ρ = 𝟙 M := by
    rw [hρ, ← Category.assoc, e1, IsIso.hom_inv_id]

  have hsec' : g.inv.fiber ≫ (((Scheme.Modules.pullback g.inv.base).map g.hom.fiber ≫
      (Scheme.Modules.pullbackComp g.inv.base g.hom.base).hom.app M) ≫ inv Y') = 𝟙 M := by
    rw [← Category.assoc, e2, IsIso.hom_inv_id]
  have : IsSplitMono g.inv.fiber := IsSplitMono.mk' ⟨_, hsec'⟩
  have : IsSplitMono ((Scheme.Modules.pullback g.hom.base).map g.inv.fiber) :=
    IsSplitMono.mk' ⟨(Scheme.Modules.pullback g.hom.base).map (retraction g.inv.fiber), by
      rw [← CategoryTheory.Functor.map_comp, IsSplitMono.id, CategoryTheory.Functor.map_id]⟩
  have : Mono ρ := by rw [hρ]; infer_instance
  have : IsSplitEpi ρ := IsSplitEpi.mk' ⟨_, hsec⟩
  have : IsIso ρ := isIso_of_mono_of_isSplitEpi ρ
  rw [← IsIso.inv_eq_of_inv_hom_id hsec]
  infer_instance

theorem nonempty_iso_of_thetaGroup {k : Type} [Field k] (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hc : L.IsCommutative) (γ : RiemannForm.thetaGroup f L hc M) :
    Nonempty ((Scheme.Modules.pullback (RiemannForm.translation f L
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (RiemannForm.thetaGroup.pt f L hc M γ))))).obj M ≅ M) := by
  have := isIso_fiber γ.1.1
  refine ⟨(Scheme.Modules.pullbackCongr ?_).app M ≪≫ (asIso γ.1.1.hom.fiber).symm⟩
  rw [RiemannForm.thetaGroup.base_eq, RiemannForm.thetaGroup.pt_apply]
  rfl

end ThetaGroupFibreIso

namespace ThetaGroupCentreLemmas

section Glue

variable {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
  {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
  (L' : RelativeGroupLaw K (pullback.snd u.f t))
  (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd u.f t)),
    (L'.mul t' P Q).1 ≫ pullback.fst u.f t =
      (u.L.mul (t' ≫ t)
        ⟨P.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1)

include hL' in

theorem g1_isCommutative : L'.IsCommutative := by
  intro T t' x y
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [hL', hL', u.comm]
  · rw [(L'.mul t' x y).2, (L'.mul t' y x).2]

theorem g2_bundle : AbelianSchemePropertyBundle K (pullback.snd u.f t) :=
  GoodReductionJacobian.AbelianSchemePropertyBundle.baseChange_of_field u.bundle t

theorem topologicalKrullDim_fibre_pullback_snd (s : ↥(Spec (CommRingCat.of K))) : topologicalKrullDim ↥((pullback.snd u.f t).base ⁻¹' {s}) = g := by
  rw [AlgebraicGeometry.topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected u.f u.bundle.smooth t
    (pullback.snd u.f t) (pullback.fst u.f t) (IsPullback.of_hasPullback u.f t) s (u.bundle.connectedFibres _)]
  exact u.dim_fibre _

theorem isInvertible_pullback_pol : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) :=
  Scheme.Modules.IsInvertible.pullback (pullback.fst u.f t) u.pol_isInvertible

theorem nonempty_pullback_thetaGroup_pt_iso (hc' : L'.IsCommutative) (M : (pullback u.f t).Modules) (γ : RiemannForm.thetaGroup (pullback.snd u.f t) L' hc' M) :
    Nonempty ((Scheme.Modules.pullback (RiemannForm.translation (pullback.snd u.f t) L'
      (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' M γ))))).obj M ≅ M) :=
  ThetaGroupFibreIso.nonempty_iso_of_thetaGroup (pullback.snd u.f t) L' hc' γ

theorem nsmul_toPoint_eq_one_iff (hc' : L'.IsCommutative) (m : ℕ) (P : L'.AlgPoints hc' K) :
    L'.nsmul (Spec.map (CommRingCat.ofHom (algebraMap K K))) m (RelativeGroupLaw.AlgPoints.toPoint P) = L'.one (Spec.map (CommRingCat.ofHom (algebraMap K K))) ↔ m • P = 0 := by
  rw [RelativeGroupLaw.AlgPoints.nsmul_eq_zero_iff, RelativeGroupLaw.isTorsionPoint_def]

include hL' in

theorem g8_bridge :
    (∀ y : SchemeHomOver t u.f, ∃ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K))) (pullback.snd u.f t), Q.1 ≫ pullback.fst u.f t = y.1) ∧
    (∀ Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K))) (pullback.snd u.f t),
      Polarisation.MemKernel (pullback.snd u.f t) L' ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) (Spec.map (CommRingCat.ofHom (algebraMap K K))) Q ↔
        Polarisation.MemKernel u.f u.L u.pol t ⟨Q.1 ≫ pullback.fst u.f t,
          by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2, RiemannForm.specMap_algebraMap_self, Category.id_comp]⟩) :=
  AlgebraicGeometry.Polarisation.exists_comp_fst_eq_and_memKernel_pullback_iff_memKernel_comp_fst u.f u.L u.pol u.pol_isInvertible
    t L' hL'

theorem point_ext_of_comp_pullback_fst (Q Q' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K))) (pullback.snd u.f t)) (h : Q.1 ≫ pullback.fst u.f t = Q'.1 ≫ pullback.fst u.f t) :
    Q = Q' := by
  apply Subtype.ext
  apply pullback.hom_ext
  · exact h
  · rw [Q.2, Q'.2]

include hL' in

theorem one_comp_pullback_fst : (L'.one (Spec.map (CommRingCat.ofHom (algebraMap K K)))).1 ≫ pullback.fst u.f t = (u.L.one t).1 := by
  have hι : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ t = t := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

  have key := hL' _ (Spec.map (CommRingCat.ofHom (algebraMap K K))) (L'.one _) (L'.one _)
  rw [L'.mul_one] at key

  set z : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ t) u.f :=
    ⟨(L'.one (Spec.map (CommRingCat.ofHom (algebraMap K K)))).1 ≫ pullback.fst u.f t, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, (L'.one _).2]⟩ with hz
  have hzz : u.L.mul _ z z = z := Subtype.ext key.symm
  have hz1 : z = u.L.one _ := by
    calc z = u.L.mul _ (u.L.mul _ (u.L.inv _ z) z) z := by rw [u.L.inv_mul_cancel, u.L.one_mul]
      _ = u.L.mul _ (u.L.inv _ z) (u.L.mul _ z z) := by rw [u.L.mul_assoc]
      _ = u.L.one _ := by rw [hzz, u.L.inv_mul_cancel]
  have h1 : z.1 = (u.L.one (Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ t)).1 := congrArg Subtype.val hz1
  rw [hz] at h1
  change (L'.one (Spec.map (CommRingCat.ofHom (algebraMap K K)))).1 ≫ pullback.fst u.f t = _ at h1
  rw [h1, ← u.L.one_natural t _ (𝟙 _) (by rw [Category.id_comp, hι]), GoodReductionJacobian.schemeHomOverComp_coe,
    Category.id_comp]

theorem eq_one_of_forall_baseScalar_smul_eq (hd : IsUnit ((d : ℕ) : S)) (c : K)
    (h : ∀ s : Γ(((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol), ⊤), baseScalar u.f t c • s = s) : c = 1 := by
  have h0 : ∀ s : Γ(((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol), ⊤), baseScalar u.f t (c - 1) • s = 0 := by
    intro s
    rw [show baseScalar u.f t (c - 1) = baseScalar u.f t c - baseScalar u.f t 1 from map_sub (baseScalarHom u.f t) _ _,
      show baseScalar u.f t (1 : K) = 1 from map_one (baseScalarHom u.f t), sub_smul, one_smul, h, sub_self]
  exact sub_eq_zero.mp (AlgebraicGeometry.PolarisedAbelianScheme.eq_zero_of_forall_baseScalar_smul_eq_zero u t _ h0)

end Glue

end ThetaGroupCentreLemmas

open ThetaGroupCentreLemmas in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_pt_eq_one_of_forall_act_comm_of_principalRoot_of_ne_zero
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))

    (L' : RelativeGroupLaw K (pullback.snd u.f t))
    (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd u.f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst u.f t =
        (u.L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1)
    (𝓛₀ : (pullback u.f t).Modules) (a b : ℕ) (hab : 1 ≤ a + b)
    (hm : 0 < g → ((a + b : ℕ) : K) ≠ 0) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hker : Polarisation.KernelTrivial (pullback.snd u.f t) L' 𝓛₀)
    (hroot : Polarisation.LocIsoOnBase (pullback.snd u.f t)
      ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol)
      (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f t) L')).obj 𝓛₀) b))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver t u.f)
    (hx0 : x 0 = u.L.one t) (hx : ∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (h + h') = u.L.mul t (x h) (x h'))
    (hxinj : Function.Injective x)
    (hxK : ∀ y : SchemeHomOver t u.f, Polarisation.MemKernel u.f u.L u.pol t y → ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), y = x h)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ h, (θ₀ h).pt = x h)
    (θ : ThetaPt u.f u.L u.pol t)
    (hcomm : ∀ (h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)),
      θ.act ((θ₀ h).act s) = (θ₀ h).act (θ.act s)) :
    θ.pt = u.L.one t := by
  classical

  have hc' : L'.IsCommutative := g1_isCommutative u t L' hL'
  have hAK := g2_bundle u t
  have hdimK := topologicalKrullDim_fibre_pullback_snd (g := g) u t
  have h𝓛K := isInvertible_pullback_pol u t
  obtain ⟨ι⟩ := (AlgebraicGeometry.Polarisation.locIsoOnBase_iff_nonempty_iso_of_field (pullback.snd u.f t) _ _).mp hroot

  obtain ⟨Φ, hΦbij, hΦ1, hΦmul, hΦpt, hΦcomm, hΦsc⟩ :=
    AlgebraicGeometry.Polarisation.ThetaPt.exists_bijective_thetaGroup_antiHom_of_compatible u.f u.L u.pol t L' hc' hL'

  have hθx : ∃ h, θ.pt = x h := by
    have hmemK : Polarisation.MemKernel (pullback.snd u.f t) L' ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol)
        (Spec.map (CommRingCat.ofHom (algebraMap K K)))
        (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd (RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' _ (Φ θ)))) :=
      (AlgebraicGeometry.Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed K (pullback.snd u.f t) L' hc'
        _ h𝓛K _).mpr (nonempty_pullback_thetaGroup_pt_iso u t L' hc' _ (Φ θ))
    obtain ⟨h, hh⟩ := hxK _ (((g8_bridge u t L' hL').2 _).mp hmemK)
    exact ⟨h, by rw [← hh]; exact Subtype.ext (hΦpt θ).symm⟩
  obtain ⟨h₀, hh₀⟩ := hθx
  rcases Nat.eq_zero_or_pos g with hg | hg
  ·
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    rw [hh₀, Subsingleton.elim h₀ 0, hx0]
  have hm' : ((a + b : ℕ) : K) ≠ 0 := hm hg

  have htor : ∀ θ₁ : ThetaPt u.f u.L u.pol t,
      (a + b) • Multiplicative.toAdd (RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' _ (Φ θ₁)) = 0 := by
    intro θ₁
    rw [← nsmul_toPoint_eq_one_iff u t L' hc']
    refine (AlgebraicGeometry.Polarisation.memKernel_iff_nsmul_add_eq_one_of_kernelTrivial
      (pullback.snd u.f t) L' hc' hAK 𝓛₀ h𝓛₀ hker a b hab _ ι K (Spec.map (CommRingCat.ofHom (algebraMap K K))) _).mp ?_
    exact (AlgebraicGeometry.Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed K (pullback.snd u.f t) L' hc'
      _ h𝓛K _).mpr (nonempty_pullback_thetaGroup_pt_iso u t L' hc' _ (Φ θ₁))

  obtain ⟨hsc_uniq, hsc_mul, hsc_one, hsc_pt⟩ :=
    AlgebraicGeometry.RiemannForm.thetaGroup.existsUnique_isScalarElement_and_isScalarElement_mul K (pullback.snd u.f t) L' hc' hAK ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) h𝓛K
  have hone : ∀ h, RiemannForm.thetaGroup.IsScalarElement (pullback.snd u.f t) L' hc' _ ⁅Φ (θ₀ h), Φ θ⁆ 1 := by
    intro h

    have hpt1 : RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' _ ⁅Φ (θ₀ h), Φ θ⁆ = 1 := by
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    obtain ⟨c, hc, -⟩ := hsc_uniq _ hpt1
    have hc1 : c = 1 := by
      apply eq_one_of_forall_baseScalar_smul_eq u t hd c
      intro s'
      have hX : (θ₀ h).act (θ.act (θ⁻¹.act (((θ₀ h)⁻¹).act s'))) = s' := by
        rw [← ThetaPt.mul_act θ, mul_inv_cancel, ThetaPt.one_act, ← ThetaPt.mul_act, mul_inv_cancel, ThetaPt.one_act]
      have key := hΦcomm (θ₀ h) θ c hc (θ⁻¹.act (((θ₀ h)⁻¹).act s'))
      rw [hcomm, hX] at key
      exact key.symm
    exact hc1 ▸ hc

  have hQ : Multiplicative.toAdd (RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' _ (Φ θ)) = 0 := by
    refine AlgebraicGeometry.RiemannForm.eq_zero_of_forall_isLevelPairingValue_one_of_forall_nonempty_iso_imp K (pullback.snd u.f t) L' hc' hAK
      𝓛₀ h𝓛₀ g hdimK ?_ (a + b) hm' _ (htor θ) ?_
    ·
      intro Q hQiso
      have hmem := (AlgebraicGeometry.Polarisation.memKernel_iff_nonempty_pullback_translation_iso_of_isAlgClosed K (pullback.snd u.f t) L' hc'
        𝓛₀ h𝓛₀ Q).mpr hQiso
      have := hker K (Spec.map (CommRingCat.ofHom (algebraMap K K))) (RelativeGroupLaw.AlgPoints.toPoint Q) hmem
      exact congrArg Additive.ofMul this
    ·
      intro P hP
      obtain ⟨h, hPh⟩ : ∃ h, P = Multiplicative.toAdd (RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' _ (Φ (θ₀ h))) := by
        have hmemK : Polarisation.MemKernel (pullback.snd u.f t) L' ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) (Spec.map (CommRingCat.ofHom (algebraMap K K))) (RelativeGroupLaw.AlgPoints.toPoint P) :=
          (AlgebraicGeometry.Polarisation.memKernel_iff_nsmul_add_eq_one_of_kernelTrivial
            (pullback.snd u.f t) L' hc' hAK 𝓛₀ h𝓛₀ hker a b hab _ ι K (Spec.map (CommRingCat.ofHom (algebraMap K K))) _).mpr ((nsmul_toPoint_eq_one_iff u t L' hc' _ P).mpr hP)
        have hmem := ((g8_bridge u t L' hL').2 _).mp hmemK
        obtain ⟨h, hh⟩ := hxK _ hmem
        refine ⟨h, Additive.toMul.injective (point_ext_of_comp_pullback_fst u t _ _ ?_)⟩
        show (RelativeGroupLaw.AlgPoints.toPoint P).1 ≫ pullback.fst u.f t =
          (RelativeGroupLaw.AlgPoints.toPoint (Multiplicative.toAdd
            (RiemannForm.thetaGroup.pt (pullback.snd u.f t) L' hc' _ (Φ (θ₀ h))))).1 ≫ pullback.fst u.f t
        rw [hΦpt (θ₀ h), hθ₀ h]
        exact congrArg Subtype.val hh
      rw [hPh]
      exact AlgebraicGeometry.RiemannForm.thetaGroup.isLevelPairingValue_of_isScalarElement_commutator
        K (pullback.snd u.f t) L' hc' hAK g hdimK ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) 𝓛₀ h𝓛K h𝓛₀ a b hab hm' ι (Φ (θ₀ h)) (Φ θ) (htor _) (htor _) 1 (hone h)

  apply Subtype.ext
  rw [← hΦpt θ, ← one_comp_pullback_fst u t L' hL', hQ]
  rfl
end S_AlgebraicGeometry_PolarisedAbelianScheme_thetaPt_pt_eq_one_of_forall_act_comm_of_principalRoot_of_ne_zero
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_thetaPt_pt_eq_one_of_forall_act_comm_of_isAlgClosed


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
p2m_open_scoped "BigOperators CategoryTheory.MonoidalCategory"

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_pt_eq_one_of_forall_act_comm_of_isAlgClosed
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver t u.f)
    (hx0 : x 0 = u.L.one t) (hx : ∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (h + h') = u.L.mul t (x h) (x h'))
    (hxinj : Function.Injective x)
    (hxK : ∀ y : SchemeHomOver t u.f, Polarisation.MemKernel u.f u.L u.pol t y → ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), y = x h)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ h, (θ₀ h).pt = x h)
    (θ : ThetaPt u.f u.L u.pol t)
    (hcomm : ∀ (h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)),
      θ.act ((θ₀ h).act s) = (θ₀ h).act (θ.act s)) :
    θ.pt = u.L.one t  := by
  classical
  obtain ⟨L, _, _, ψ, hepi, L', hL', 𝓛₀, a, b, hab, h𝓛₀, hker, hroot, xL, θL, θ', hxL1, hxL0, hxLmul, hxLinj, hxLK, hθL, hθ', hcommL⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_isAlgClosed_principalRoot_thetaPt_of_rootedSymmetricOfType δ hδd hd u hu t x hx0 hx hxinj hxK θ₀ hθ₀ θ hcomm

  have hm : 0 < g → ((a + b : ℕ) : L) ≠ 0 := fun hg =>
    AlgebraicGeometry.PolarisedAbelianScheme.natCast_add_ne_zero_of_principalRoot_of_rootedSymmetricOfType_of_isAlgClosed δ hδd hd u
      (Spec.map (CommRingCat.ofHom ψ) ≫ t) L' hL' 𝓛₀ a b hab h𝓛₀ hker hroot hu hg
  have hptL : θ'.pt = u.L.one _ :=
    AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_pt_eq_one_of_forall_act_comm_of_principalRoot_of_ne_zero δ hδd hd u (Spec.map (CommRingCat.ofHom ψ) ≫ t) L' hL' 𝓛₀ a b hab hm h𝓛₀ hker hroot
      xL hxL0 hxLmul hxLinj hxLK θL hθL θ' hcommL

  apply Subtype.ext
  have := hepi
  apply (cancel_epi (Spec.map (CommRingCat.ofHom ψ))).mp
  rw [← hθ', hptL]

  have := congrArg Subtype.val (u.L.one_natural t (Spec.map (CommRingCat.ofHom ψ) ≫ t) (Spec.map (CommRingCat.ofHom ψ)) rfl)
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
  exact this.symm
end S_AlgebraicGeometry_PolarisedAbelianScheme_thetaPt_pt_eq_one_of_forall_act_comm_of_isAlgClosed
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_forall_eq_zero_of_commutatorPairing_of_rootedSymmetricOfType


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.forall_eq_zero_of_commutatorPairing_of_rootedSymmetricOfType
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u)
    {R : Type} [CommRing R] [Algebra S R]
    (ζ : R) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S R))) u.f)
    (hx0 : x 0 = u.L.one _) (hx : ∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (h + h') = u.L.mul _ (x h) (x h'))
    (hxinj : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) (h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))),
      Spec.map (CommRingCat.ofHom sk) ≫ (x h).1 = Spec.map (CommRingCat.ofHom sk) ≫ (x h').1 → h = h')
    (hxK : ∀ (R'' : Type) [CommRing R''] [Algebra R R'']
      (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap R R'').comp (algebraMap S R)))) u.f),
      Polarisation.MemKernel u.f u.L u.pol _ y ↔
        ∃ (m : ℕ) (r : Fin m → R''), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))),
          Spec.map (CommRingCat.ofHom (algebraMap R'' (Localization.Away (r j)))) ≫ y.1 =
            Spec.map (CommRingCat.ofHom ((algebraMap R'' (Localization.Away (r j))).comp (algebraMap R R''))) ≫ (x h).1)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R)))) (hθ₀ : ∀ k, (θ₀ k).pt = x k)
    (e : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → Rˣ)
    (he : ∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))))).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) = baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))) (e k k' : R) • (θ₀ k').act ((θ₀ k).act s))
    (ε : ((((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) → R) (hε : CompleteOrthogonalIdempotents ε)
    (hεe : ∀ (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))), ε B * (e k k' : R) = ε B * ζ ^ (B k k').val) :
    ∀ B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d, ε B ≠ 0 →
      ∀ k : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), (∀ k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), B k k' = 0) → k = 0  := by
  classical
  intro B hBne k hk
  obtain ⟨K, _, _, φ, hφ, xK, θK, hxK1, hxK0, hxKmul, hxKinj, hxKK, hθK, hcommK⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_isAlgClosed_typePoints_thetaPt_of_idempotent_ne_zero δ hδd u ζ hζ hζu x hx0 hx hxinj hxK θ₀ hθ₀ e he ε hε hεe B hBne

  have hone : ∀ {R' : Type} [CommRing R'] (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S)),
      baseScalar u.f t' (1 : R') = 1 := by
    intro R' _ t'
    simp [baseScalar, map_one]
  have hc : ∀ (k' : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))
      (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R)))))).obj u.pol, ⊤)),
      (θK k).act ((θK k').act s) = (θK k').act ((θK k).act s) := by
    intro k' s
    rw [hcommK k k' s, hk k', ZMod.val_zero, pow_zero, hone, one_smul]
  have hpt := AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_pt_eq_one_of_forall_act_comm_of_isAlgClosed δ hδd hd u hu (Spec.map (CommRingCat.ofHom (φ.comp (algebraMap S R))))
    xK hxK0 hxKmul hxKinj hxKK θK hθK (θK k) hc
  apply hxKinj
  rw [← hθK k, hpt, hxK0]
end S_AlgebraicGeometry_PolarisedAbelianScheme_forall_eq_zero_of_commutatorPairing_of_rootedSymmetricOfType
end FermatProofs
