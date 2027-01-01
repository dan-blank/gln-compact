import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.SchrodingerFrameIdempotents
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ReframeExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.LocalPullbackOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaAdaptedOfPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaAdaptedOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoOfReframe
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackOfReframe
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoSymmetric
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoOfPullback
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_IsReframe_isUnit


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] {X X' : FramedPolarisedAbelianScheme g N n S}
    {U : Matrix (Fin (N + 1)) (Fin (N + 1)) S} (h : X.IsChangeOfFrame U X') : IsUnit U := by
  classical
  obtain ⟨P', h₁, h₂, -, hσ⟩ := h

  set ρ : S → ↑(X.A.presheaf.obj (Opposite.op ⊤)) :=
    fun s => (X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s) with hρ
  have hρmul : ∀ s t : S, ρ (s * t) = ρ s * ρ t := fun s t => by simp only [hρ, map_mul]
  have hρsum : ∀ (v : Fin (N + 1) → S), ρ (∑ i, v i) = ∑ i, ρ (v i) := fun v => by simp only [hρ, map_sum]

  have hB := X.frame_basis
  have hB' : Function.Bijective fun c : Fin (N + 1) → S => ∑ i, ρ (c i) • P'.σ i := h₂
  have hBσ : Function.Bijective fun c : Fin (N + 1) → S => ∑ i, ρ (c i) • X.frame.σ i := hB

  have hcomp : (fun c : Fin (N + 1) → S => ∑ i, ρ (c i) • P'.σ i) =
      (fun c : Fin (N + 1) → S => ∑ i, ρ (c i) • X.frame.σ i) ∘ (fun v => Matrix.vecMul v U) := by
    funext c
    simp only [Function.comp_apply]
    have hσ' : ∀ i, P'.σ i = ∑ j, ρ (U i j) • X.frame.σ j := hσ
    simp_rw [hσ', Finset.smul_sum, smul_smul, ← hρmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_smul, ← hρsum]
    rfl
  have hv : Function.Surjective (fun v : Fin (N + 1) → S => Matrix.vecMul v U) := by
    intro w
    obtain ⟨c, hc⟩ := hB'.2 ((fun c : Fin (N + 1) → S => ∑ i, ρ (c i) • X.frame.σ i) w)
    rw [hcomp] at hc
    exact ⟨c, hBσ.1 hc⟩
  exact Matrix.vecMul_surjective_iff_isUnit.1 hv
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_IsReframe_isUnit
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.IsChangeOfFrame.isUnit
    {g N n : ℕ} {S : Type} [CommRing S] {X X' : FramedPolarisedAbelianScheme g N n S}
    {U : Matrix (Fin (N + 1)) (Fin (N + 1)) S} (h : X.IsChangeOfFrame U X') : IsUnit U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_IsReframe_isUnit.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_refl


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) :
    FramedPolarisedAbelianScheme.Iso X X := by
  refine ⟨Iso.refl X.A, by rw [Iso.refl_hom, Category.id_comp], ?_, ?_, ?_, ?_⟩
  · rw [Iso.refl_hom, Category.id_comp]
  · intro T t x y
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    simp only [Iso.refl_hom, Category.comp_id]
  · intro i
    rw [Iso.refl_hom, Category.comp_id]
  · intro s
    refine ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (X.f ⁻¹ᵁ ⊤).ι).mapIso ?_⟩⟩
    rw [Iso.refl_hom]
    exact (Scheme.Modules.pullbackId X.A).app X.pol
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_refl
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_refl
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) :
    FramedPolarisedAbelianScheme.Iso X X := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_refl.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_app_unit_and_toProj_eq_comp_of_iso


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace O2Sol

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem bijective_pullbackLocalSection_of_isIso {Y P : Scheme.{u}} (p : P ⟶ Y) [IsIso p] (M : Y.Modules) :
    Function.Bijective (fun s : Γ(M, ⊤) => Scheme.Modules.pullbackLocalSection p s) := by
  let e : P ≅ Y := asIso p
  have e' : M ≅ (Scheme.Modules.pushforward e.hom).obj ((Scheme.Modules.pushforward e.inv).obj M) :=
    ((Scheme.Modules.pushforwardId Y).app _).symm ≪≫ ((Scheme.Modules.pushforwardCongr e.inv_hom_id).app _).symm ≪≫
      ((Scheme.Modules.pushforwardComp e.inv e.hom).app _).symm
  have hu : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M) :=
    (Scheme.Modules.pullbackPushforwardAdjunction e.hom).isIso_unit_app_of_iso e'
  set u := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M with hu_def
  have h1 : ∀ s : Γ(M, ⊤), (inv u).app ⊤ (u.app ⊤ s) = s := by
    intro s
    change (u ≫ inv u).app ⊤ s = s
    rw [IsIso.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  have h2 : ∀ y, u.app ⊤ ((inv u).app ⊤ y) = y := by
    intro y
    change (inv u ≫ u).app ⊤ y = y
    rw [IsIso.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  exact Function.bijective_iff_has_inverse.mpr ⟨fun y => (inv u).app ⊤ y, fun s => h1 s, fun y => h2 y⟩

theorem map_app {M M' : X.Modules} (φ : M ⟶ M') {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    M'.presheaf.map i.op (φ.app U s) = φ.app V (M.presheaf.map i.op s) := by
  have := (φ.mapPresheaf).naturality i.op
  exact (congrFun (congrArg (fun k => (ConcreteCategory.hom k : Γ(M, U) → Γ(M', V))) this) s).symm

theorem app_bijective_of_iso {M M' : X.Modules} (e : M ≅ M') (U : X.Opens) :
    Function.Bijective (e.hom.app U : Γ(M, U) → Γ(M', U)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨e.inv.app U, fun x => ?_, fun y => ?_⟩
  · change (e.hom.app U ≫ e.inv.app U) x = x
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  · change (e.inv.app U ≫ e.hom.app U) y = y
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

theorem app_sum_smul {M M' : X.Modules} (θ : M ⟶ M') (U : X.Opens) {ι : Type*} [Fintype ι]
    (c : ι → Γ(X, U)) (s : ι → Γ(M, U)) :
    θ.app U (∑ j, c j • s j) = ∑ j, c j • θ.app U (s j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => Scheme.Modules.Hom.app_smul θ (c j) (s j)

noncomputable def mapIso {f : X ⟶ Spec (CommRingCat.of R)} {M M' : X.Modules} {N : ℕ}
    (P : Scheme.Modules.ProjPresentation M f N) (e : M ≅ M') : Scheme.Modules.ProjPresentation M' f N where
  σ i := e.hom.app ⊤ (P.σ i)
  toProj := P.toProj
  toProj_π := P.toProj_π
  frame i V hV := by
    have hb := P.frame i V hV
    have heq : (fun g : Γ(X, V) => g • (M'.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (e.hom.app ⊤ (P.σ i)) : Γ(M', V))) =
        (e.hom.app V) ∘ (fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (P.σ i) : Γ(M, V))) := by
      funext g
      simp only [Function.comp_apply, map_app, Scheme.Modules.Hom.app_smul]
    rw [heq]
    exact (app_bijective_of_iso e V).comp hb
  app_ratio_smul i j := by
    have h0 := congrArg (e.hom.app _) (P.app_ratio_smul i j)
    rw [Scheme.Modules.Hom.app_smul] at h0
    rw [map_app, map_app]
    exact h0

theorem appLE_top_top {Y : Scheme.{u}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_top = f.appTop := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

end O2Sol

theorem solution
    {S : Type u} [CommRing S] {N : ℕ} {A A' : Scheme.{u}} (e : A ≅ A')
    {f : A ⟶ Spec (.of S)} {f' : A' ⟶ Spec (.of S)} (he : e.hom ≫ f' = f)
    {M : A.Modules} {M' : A'.Modules} (ψ : (Scheme.Modules.pullback e.hom).obj M' ≅ M)
    (P' : M'.ProjPresentation f' N) (h₁ : IsClosedImmersion P'.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis f' M' P'.σ) :
    ∃ P : M.ProjPresentation f N,
      (∀ i : Fin (N + 1), P.σ i =
        ψ.hom.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app M').app ⊤) (P'.σ i))) ∧
      P.toProj = e.hom ≫ P'.toProj ∧ IsClosedImmersion P.toProj ∧ Scheme.Modules.IsSectionBasis f M P.σ := by
  classical
  subst he
  obtain ⟨Q, hQσ, hQt⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq e.hom P'
  have := h₁
  refine ⟨O2Sol.mapIso Q ψ, fun i => ?_, ?_, ?_, ?_⟩
  · show ψ.hom.app ⊤ (Q.σ i) = _
    rw [hQσ]
  · show Q.toProj = _
    exact hQt
  · show IsClosedImmersion Q.toProj
    rw [hQt]; infer_instance
  ·
    have hscal : ∀ r : S, ((e.hom ≫ f').appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom r) =
        e.hom.appTop ((f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom r)) := by
      intro r
      rw [O2Sol.appLE_top_top, O2Sol.appLE_top_top, Scheme.Hom.comp_appTop]
      rfl
    have hpls := O2Sol.bijective_pullbackLocalSection_of_isIso e.hom M'
    have hψ := O2Sol.app_bijective_of_iso ψ ⊤
    show Function.Bijective fun c : Fin (N + 1) → S =>
      ∑ i, ((e.hom ≫ f').appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i)) • ψ.hom.app ⊤ (Q.σ i)
    have key : (fun c : Fin (N + 1) → S =>
        ∑ i, ((e.hom ≫ f').appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i)) • ψ.hom.app ⊤ (Q.σ i)) =
        (fun y => ψ.hom.app ⊤ y) ∘ (fun s : Γ(M', ⊤) => Scheme.Modules.pullbackLocalSection e.hom s) ∘
          (fun c : Fin (N + 1) → S => ∑ i, ((f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • P'.σ i) := by
      funext c
      simp only [Function.comp_apply]
      rw [Scheme.Modules.pullbackLocalSection_sum]
      simp_rw [Scheme.Modules.pullbackLocalSection_smul]
      trans ∑ i, e.hom.appTop ((f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) •
          ψ.hom.app ⊤ (Scheme.Modules.pullbackLocalSection e.hom (P'.σ i))
      · exact Finset.sum_congr rfl fun i _ => by rw [hscal, hQσ, ← Scheme.Modules.pullbackLocalSection_def]
      · exact (O2Sol.app_sum_smul ψ.hom ⊤ _ _).symm
    rw [key]
    exact hψ.comp (hpls.comp h₂)
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_app_unit_and_toProj_eq_comp_of_iso
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_sigma_eq_app_unit_and_toProj_eq_comp_of_iso
    {S : Type u} [CommRing S] {N : ℕ} {A A' : Scheme.{u}} (e : A ≅ A')
    {f : A ⟶ Spec (.of S)} {f' : A' ⟶ Spec (.of S)} (he : e.hom ≫ f' = f)
    {M : A.Modules} {M' : A'.Modules} (ψ : (Scheme.Modules.pullback e.hom).obj M' ≅ M)
    (P' : M'.ProjPresentation f' N) (h₁ : IsClosedImmersion P'.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis f' M' P'.σ) :
    ∃ P : M.ProjPresentation f N,
      (∀ i : Fin (N + 1), P.σ i =
        ψ.hom.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app M').app ⊤) (P'.σ i))) ∧
      P.toProj = e.hom ≫ P'.toProj ∧ IsClosedImmersion P.toProj ∧ Scheme.Modules.IsSectionBasis f M P.σ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_sigma_eq_app_unit_and_toProj_eq_comp_of_iso.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_of_forall_sigma_eq_smul


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X Y : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X Y)
    (P : Scheme.Modules.ProjPresentation X.pol X.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis X.f X.pol P.σ)
    (c : Γ(X.A, ⊤)) (hc : IsUnit c) (hσ : ∀ i : Fin (N + 1), P.σ i = c • X.frame.σ i) :
    FramedPolarisedAbelianScheme.Iso (⟨X.toPolarisedAbelianScheme, P, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n S) Y := by
  have hP : P.toProj = X.frame.toProj :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_of_sigma_eq_smul X.frame P c hc hσ
  obtain ⟨e, he, hproj, hmul, hPt, hsheaf⟩ := h
  refine ⟨e, he, ?_, hmul, hPt, hsheaf⟩
  show e.hom ≫ Y.frame.toProj = P.toProj
  rw [hP]; exact hproj
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_of_forall_sigma_eq_smul
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_mk_of_iso_of_forall_sigma_eq_smul
    {g N n : ℕ} {S : Type} [CommRing S] (X Y : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X Y)
    (P : Scheme.Modules.ProjPresentation X.pol X.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis X.f X.pol P.σ)
    (c : Γ(X.A, ⊤)) (hc : IsUnit c) (hσ : ∀ i : Fin (N + 1), P.σ i = c • X.frame.σ i) :
    FramedPolarisedAbelianScheme.Iso (⟨X.toPolarisedAbelianScheme, P, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n S) Y := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_of_forall_sigma_eq_smul.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_trans


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace FramedIso31

universe u

variable {g N n : ℕ}

theorem mul_val_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (ht : t₁ = t₂) (P₁ Q₁ : SchemeHomOver t₁ f)
    (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst ht
  cases Subtype.ext hP
  cases Subtype.ext hQ
  rfl

noncomputable def restrictPolIso {S : Type u} [CommRing S] {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    {f' : A' ⟶ Spec (CommRingCat.of S)} (k : A' ⟶ A) (hk : k ≫ f = f') (U : (Spec (CommRingCat.of S)).Opens)
    (M M' : A.Modules)
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M') :
    (Scheme.Modules.pullback (f' ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback k).obj M) ≅
      (Scheme.Modules.pullback (f' ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback k).obj M') := by
  have hle : f' ⁻¹ᵁ U ≤ k ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hk]
  let r := k.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ U) hle
  have hr : r ≫ (f ⁻¹ᵁ U).ι = (f' ⁻¹ᵁ U).ι ≫ k := Scheme.Hom.resLE_comp_ι _ _
  refine ((Scheme.Modules.pullbackComp (f' ⁻¹ᵁ U).ι k).app M) ≪≫
    (Scheme.Modules.pullbackCongr hr.symm).app M ≪≫ ((Scheme.Modules.pullbackComp r (f ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback r).mapIso e ≪≫ ((Scheme.Modules.pullbackComp r (f ⁻¹ᵁ U).ι).app M') ≪≫
    (Scheme.Modules.pullbackCongr hr).app M' ≪≫ ((Scheme.Modules.pullbackComp (f' ⁻¹ᵁ U).ι k).app M').symm

noncomputable def shrinkPolIso {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    {U U' : (Spec (CommRingCat.of S)).Opens} (hU : U' ≤ U) (M M' : A.Modules)
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M') :
    (Scheme.Modules.pullback (f ⁻¹ᵁ U').ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U').ι).obj M' := by
  have hle : f ⁻¹ᵁ U' ≤ f ⁻¹ᵁ U := f.preimage_mono hU
  have hι : A.homOfLE hle ≫ (f ⁻¹ᵁ U).ι = (f ⁻¹ᵁ U').ι := Scheme.homOfLE_ι _ _
  refine (Scheme.Modules.pullbackCongr hι.symm).app M ≪≫ ((Scheme.Modules.pullbackComp _ _).app M).symm ≪≫
    (Scheme.Modules.pullback (A.homOfLE hle)).mapIso e ≪≫ ((Scheme.Modules.pullbackComp _ _).app M') ≪≫
    (Scheme.Modules.pullbackCongr hι).app M'

theorem iso_trans {S : Type u} [CommRing S] (X X' X'' : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X X') (h' : FramedPolarisedAbelianScheme.Iso X' X'') :
    FramedPolarisedAbelianScheme.Iso X X'' := by
  obtain ⟨e, he, hproj, hmul, hP, polarization_condition⟩ := h
  obtain ⟨e', he', hproj', hmul', hP', hpol'⟩ := h'
  have hee' : (e ≪≫ e').hom ≫ X''.f = X.f := by rw [Iso.trans_hom, Category.assoc, he', he]
  refine ⟨e ≪≫ e', hee', ?_, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hproj', hproj]
  · intro T t x y
    calc (X.L.mul t x y).1 ≫ (e ≪≫ e').hom = ((X.L.mul t x y).1 ≫ e.hom) ≫ e'.hom := by simp
      _ = _ := by
        rw [hmul t x y, hmul']
        apply mul_val_congr X''.L rfl <;> simp
  · intro i
    rw [Iso.trans_hom, ← Category.assoc, hP i, hP' i]
  · intro p
    obtain ⟨U, hpU, ⟨eU⟩⟩ := polarization_condition p
    obtain ⟨U', hpU', ⟨eU'⟩⟩ := hpol' p
    refine ⟨U ⊓ U', ⟨hpU, hpU'⟩, ⟨?_⟩⟩
    have a := shrinkPolIso (f := X.f) (inf_le_left : U ⊓ U' ≤ U) _ _ eU
    have b := shrinkPolIso (f := X'.f) (inf_le_right : U ⊓ U' ≤ U') _ _ eU'
    have b' := restrictPolIso e.hom he (U ⊓ U') _ _ b
    refine ?_ ≪≫ b' ≪≫ a
    refine (Scheme.Modules.pullback (X.f ⁻¹ᵁ (U ⊓ U')).ι).mapIso ?_
    exact ((Scheme.Modules.pullbackComp e.hom e'.hom).app X''.pol).symm

end FramedIso31

end

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X X' X'' : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X X') (h' : FramedPolarisedAbelianScheme.Iso X' X'') :
    FramedPolarisedAbelianScheme.Iso X X'' :=
  FramedIso31.iso_trans X X' X'' h h'
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_trans
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_trans
    {g N n : ℕ} {S : Type} [CommRing S] (X X' X'' : FramedPolarisedAbelianScheme g N n S)
    (h : FramedPolarisedAbelianScheme.Iso X X') (h' : FramedPolarisedAbelianScheme.Iso X' X'') :
    FramedPolarisedAbelianScheme.Iso X X'' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_trans.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isPullback_of_isPullback


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace FramedIso31

universe u

variable {g N n : ℕ}

theorem mul_val_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (ht : t₁ = t₂) (P₁ Q₁ : SchemeHomOver t₁ f)
    (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst ht
  cases Subtype.ext hP
  cases Subtype.ext hQ
  rfl

theorem iso_of_isPullback_of_isPullback {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (Y Y' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) (h' : FramedPolarisedAbelianScheme.IsPullback φ X Y') :
    FramedPolarisedAbelianScheme.Iso Y Y' := by
  let : Algebra S S' := φ.toAlgebra
  obtain ⟨gY, hg, hmul, hP, ⟨eY⟩, hproj⟩ := h
  obtain ⟨gY', hg', hmul', hP', ⟨eY'⟩, hproj'⟩ := h'

  let eh : Y.A ⟶ Y'.A := hg'.lift gY Y.f hg.w
  let ei : Y'.A ⟶ Y.A := hg.lift gY' Y'.f hg'.w
  have eh_g : eh ≫ gY' = gY := hg'.lift_fst _ _ _
  have eh_f : eh ≫ Y'.f = Y.f := hg'.lift_snd _ _ _
  have ei_g : ei ≫ gY = gY' := hg.lift_fst _ _ _
  have ei_f : ei ≫ Y.f = Y'.f := hg.lift_snd _ _ _
  let e : Y.A ≅ Y'.A :=
    { hom := eh, inv := ei,
      hom_inv_id := by
        apply hg.hom_ext
        · rw [Category.assoc, ei_g, eh_g, Category.id_comp]
        · rw [Category.assoc, ei_f, eh_f, Category.id_comp]
      inv_hom_id := by
        apply hg'.hom_ext
        · rw [Category.assoc, eh_g, ei_g, Category.id_comp]
        · rw [Category.assoc, eh_f, ei_f, Category.id_comp] }
  have ehom : e.hom = eh := rfl
  have eh_g' : e.hom ≫ gY' = gY := eh_g
  have eh_f' : e.hom ≫ Y'.f = Y.f := eh_f
  refine ⟨e, eh_f, ?_, ?_, ?_, ?_⟩
  ·
    apply (ProjSpace.isPullback_map S S' N).hom_ext
    · rw [Category.assoc, hproj', ← Category.assoc, ehom, eh_g, hproj]
    · rw [Category.assoc, Y'.frame.toProj_π, Y.frame.toProj_π, ehom, eh_f]
  · intro T t x y
    apply hg'.hom_ext
    · rw [Category.assoc, eh_g', hmul t x y, hmul']
      apply mul_val_congr X.L rfl
      · simp only [Category.assoc, eh_g']
      · simp only [Category.assoc, eh_g']
    · rw [Category.assoc, eh_f', (Y.L.mul t x y).2, (Y'.L.mul t _ _).2]
  · intro i
    apply hg'.hom_ext
    · rw [Category.assoc, ehom, eh_g, hP i, hP' i]
    · rw [Category.assoc, ehom, eh_f, (Y.P i).2, (Y'.P i).2]
  · intro p
    refine ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (Y.f ⁻¹ᵁ ⊤).ι).mapIso ?_⟩⟩
    exact (Scheme.Modules.pullback e.hom).mapIso eY'.symm ≪≫ (Scheme.Modules.pullbackComp e.hom gY').app X.pol ≪≫
      (Scheme.Modules.pullbackCongr (by rw [ehom, eh_g] : e.hom ≫ gY' = gY)).app X.pol ≪≫ eY

end FramedIso31

end

theorem solution
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (Y Y' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) (h' : FramedPolarisedAbelianScheme.IsPullback φ X Y') :
    FramedPolarisedAbelianScheme.Iso Y Y' :=
  FramedIso31.iso_of_isPullback_of_isPullback φ X Y Y' h h'
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isPullback_of_isPullback
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isPullback_of_isPullback
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (Y Y' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) (h' : FramedPolarisedAbelianScheme.IsPullback φ X Y') :
    FramedPolarisedAbelianScheme.Iso Y Y' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_of_isPullback_of_isPullback.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_iso_nonempty_pullback_pol_iso_of_isPullback_of_isPullback


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_iso_nonempty_pullback_pol_iso_of_isPullback_of_isPullback.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Spec Spec.map Scheme Scheme.Modules.pullbackCongr Scheme.Modules Scheme.Modules.pullbackComp PolarisedAbelianScheme PolarisedAbelianScheme.IsPullback"
namespace PolarisedAbelianScheme
p2m_export "AlgebraicGeometry.PolarisedAbelianScheme" "Iso L A P f pol"
namespace H2Aux
p2m_open "AlgebraicGeometry.PolarisedAbelianScheme AlgebraicGeometry"

theorem exists_iso {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A B B' : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (fB : B ⟶ Spec (CommRingCat.of S'))
    (fB' : B' ⟶ Spec (CommRingCat.of S')) (gA : B ⟶ A) (gA' : B' ⟶ A)
    (hg : CategoryTheory.IsPullback gA fB f (Spec.map (CommRingCat.ofHom φ)))
    (hg' : CategoryTheory.IsPullback gA' fB' f (Spec.map (CommRingCat.ofHom φ))) :
    ∃ e : B ≅ B', e.hom ≫ gA' = gA ∧ e.hom ≫ fB' = fB :=
  ⟨hg.isoIsPullback _ _ hg', CategoryTheory.IsPullback.isoIsPullback_hom_fst _ _ hg hg',
    CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ hg hg'⟩

end AlgebraicGeometry.PolarisedAbelianScheme.H2Aux

theorem solution
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (v v' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u v) (h' : PolarisedAbelianScheme.IsPullback φ u v') :
    ∃ (e : v.A ≅ v'.A) (he : e.hom ≫ v'.f = v.f),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t v.f),
        (v.L.mul t x y).1 ≫ e.hom =
          (v'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
            ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1) ∧
      (∀ i, (v.P i).1 ≫ e.hom = (v'.P i).1) ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj v'.pol ≅ v.pol) := by
  obtain ⟨gA, hg, hmul, hP, ⟨ι⟩⟩ := h
  obtain ⟨gA', hg', hmul', hP', ⟨ι'⟩⟩ := h'
  obtain ⟨e, hegA, hef⟩ := PolarisedAbelianScheme.H2Aux.exists_iso φ u.f v.f v'.f gA gA' hg hg'
  refine ⟨e, hef, ?_, ?_, ⟨?_⟩⟩
  · intro T t x y
    apply hg'.hom_ext
    · rw [Category.assoc, hegA, hmul, hmul']
      congr 2
      · exact Subtype.ext (by change x.1 ≫ gA = (x.1 ≫ e.hom) ≫ gA'; rw [Category.assoc, hegA])
      · exact Subtype.ext (by change y.1 ≫ gA = (y.1 ≫ e.hom) ≫ gA'; rw [Category.assoc, hegA])
    · conv_lhs => rw [Category.assoc, hef, (v.L.mul t x y).2]
      exact ((v'.L.mul t _ _).2).symm
  · intro i
    apply hg'.hom_ext
    · rw [Category.assoc, hegA, hP, hP']
    · conv_lhs => rw [Category.assoc, hef, (v.P i).2]
      exact ((v'.P i).2).symm
  · exact (Scheme.Modules.pullback e.hom).mapIso ι'.symm ≪≫ (Scheme.Modules.pullbackComp e.hom gA').app u.pol ≪≫
      (Scheme.Modules.pullbackCongr hegA).app u.pol ≪≫ ι
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_iso_nonempty_pullback_pol_iso_of_isPullback_of_isPullback
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_iso_nonempty_pullback_pol_iso_of_isPullback_of_isPullback
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (v v' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u v) (h' : PolarisedAbelianScheme.IsPullback φ u v') :
    ∃ (e : v.A ≅ v'.A) (he : e.hom ≫ v'.f = v.f),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t v.f),
        (v.L.mul t x y).1 ≫ e.hom =
          (v'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
            ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1) ∧
      (∀ i, (v.P i).1 ≫ e.hom = (v'.P i).1) ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj v'.pol ≅ v.pol) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_iso_nonempty_pullback_pol_iso_of_isPullback_of_isPullback.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_hom_comp_toProj_eq


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g (N + 1) n S)
    (X' : FramedPolarisedAbelianScheme g N n S)
    (e : u.A ≅ X'.A) (he : e.hom ≫ X'.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (X'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (X'.P i).1)
    (ψ : (Scheme.Modules.pullback e.hom).obj X'.pol ≅ u.pol)
    (P : Scheme.Modules.ProjPresentation u.pol u.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis u.f u.pol P.σ) (hto : P.toProj = e.hom ≫ X'.frame.toProj) :
    FramedPolarisedAbelianScheme.Iso (⟨u, P, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n S) X' := by
  refine ⟨e, he, ?_, hmul, hP, fun s => ⟨⊤, trivial, ⟨?_⟩⟩⟩
  · exact hto.symm
  · exact (Scheme.Modules.pullback (u.f ⁻¹ᵁ ⊤).ι).mapIso ψ
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_hom_comp_toProj_eq
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_mk_of_iso_hom_comp_toProj_eq
    {g N n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g (N + 1) n S)
    (X' : FramedPolarisedAbelianScheme g N n S)
    (e : u.A ≅ X'.A) (he : e.hom ≫ X'.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (X'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (X'.P i).1)
    (ψ : (Scheme.Modules.pullback e.hom).obj X'.pol ≅ u.pol)
    (P : Scheme.Modules.ProjPresentation u.pol u.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis u.f u.pol P.σ) (hto : P.toProj = e.hom ≫ X'.frame.toProj) :
    FramedPolarisedAbelianScheme.Iso (⟨u, P, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n S) X' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_iso_mk_of_iso_hom_comp_toProj_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isReframe_mk_of_forall_eq_sum_baseScalar_smul_pullbackLocalSection


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ReframePullbackSection

section

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (M : A.Modules)

theorem appLE_top_top {X Y : Scheme.{0}} (g : X ⟶ Y) : g.appLE ⊤ ⊤ le_top = g.appTop :=
  (Scheme.Hom.app_eq_appLE g).symm

theorem appLE_top_top_apply {X Y : Scheme.{0}} (g : X ⟶ Y) (y : Γ(Y, ⊤)) :
    (g.appLE ⊤ ⊤ le_top).hom y = g.appTop.hom y := by
  rw [appLE_top_top]

theorem fst_app_appLE (w : S) :
    (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))).app ⊤
        ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom w)) =
      baseScalar f (𝟙 (Spec (CommRingCat.of S))) w := by
  rw [appLE_top_top_apply]
  change ((f.appTop ≫ (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom w)) = _
  rw [← Scheme.Hom.comp_appTop, pullback.condition, Category.comp_id]
  rfl

theorem pullbackLocalSection_sum {X Y : Scheme.{0}} (φ : X ⟶ Y) (L : Y.Modules) (U : Y.Opens)
    {ι : Type} (s : Finset ι) (x : ι → Γ(L, U)) :
    Scheme.Modules.pullbackLocalSection φ (∑ j ∈ s, x j) = ∑ j ∈ s, Scheme.Modules.pullbackLocalSection φ (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.Modules.pullbackLocalSection_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Scheme.Modules.pullbackLocalSection_add, ih]

scoped instance isIso_fst_id : IsIso (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))) := inferInstance

theorem pullbackLocalSection_fst_injective :
    Function.Injective (fun s : Γ(M, ⊤) =>
      (Scheme.Modules.pullbackLocalSection (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))) s :
        Γ((Scheme.Modules.pullback (pullback.fst f (𝟙 (Spec (CommRingCat.of S))))).obj M,
          (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤))) := by
  have hV : (⊤ : A.Opens) ≤ (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))).opensRange := by
    intro x _
    obtain ⟨y, hy⟩ := (Scheme.homeoOfIso (asIso (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))))).surjective x
    exact ⟨y, hy⟩
  exact (Scheme.Modules.bijective_unit_app_of_le_opensRange (pullback.fst f (𝟙 (Spec (CommRingCat.of S)))) M ⊤ hV).1

end

end ReframePullbackSection
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isReframe_mk_of_forall_eq_sum_baseScalar_smul_pullbackLocalSection.ReframePullbackSection"

open ReframePullbackSection in
theorem solution
    {g N n : ℕ} {δ : Fin g → ℕ} [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (P : Scheme.Modules.ProjPresentation X.pol X.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis X.f X.pol P.σ)
    (τ τ' : ((i : Fin g) → ZMod (δ i)) →
      Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤))
    (hτ : ∀ i : Fin (N + 1), τ (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (X.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
          (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)))
    (hτ' : ∀ i : Fin (N + 1), τ' (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (P.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
          (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)))
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (hW : ∀ i : Fin (N + 1), τ' (e i) =
      ∑ j : Fin (N + 1), Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (W i j) • τ (e j)) :
    X.IsChangeOfFrame W ⟨X.toPolarisedAbelianScheme, P, h₁, h₂⟩ := by
  refine ⟨P, h₁, h₂, rfl, fun i => ?_⟩
  apply ReframePullbackSection.pullbackLocalSection_fst_injective X.f X.pol
  change Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (P.σ i) =
    Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (∑ j : Fin (N + 1),
      ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (W i j))) • X.frame.σ j)
  rw [ReframePullbackSection.pullbackLocalSection_sum, ← hτ' i, hW i]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Scheme.Modules.pullbackLocalSection_smul, ReframePullbackSection.fst_app_appLE, hτ j]
  rfl
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isReframe_mk_of_forall_eq_sum_baseScalar_smul_pullbackLocalSection
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isChangeOfFrame_mk_of_forall_eq_sum_baseScalar_smul_pullbackLocalSection
    {g N n : ℕ} {δ : Fin g → ℕ} [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (P : Scheme.Modules.ProjPresentation X.pol X.f N) (h₁ : IsClosedImmersion P.toProj)
    (h₂ : Scheme.Modules.IsSectionBasis X.f X.pol P.σ)
    (τ τ' : ((i : Fin g) → ZMod (δ i)) →
      Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol, ⊤))
    (hτ : ∀ i : Fin (N + 1), τ (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (X.frame.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
          (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)))
    (hτ' : ∀ i : Fin (N + 1), τ' (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) (P.σ i) :
        Γ((Scheme.Modules.pullback (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))))).obj X.pol,
          (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ⁻¹ᵁ ⊤)))
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) S)
    (hW : ∀ i : Fin (N + 1), τ' (e i) =
      ∑ j : Fin (N + 1), Polarisation.baseScalar X.f (𝟙 (Spec (CommRingCat.of S))) (W i j) • τ (e j)) :
    X.IsChangeOfFrame W ⟨X.toPolarisedAbelianScheme, P, h₁, h₂⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isReframe_mk_of_forall_eq_sum_baseScalar_smul_pullbackLocalSection.solution
end
namespace FermatProofs.S_Ideal_exists_span_eq_top_forall_exists_ringHom_localizationAway_idempotent_eq_one


open scoped BigOperators

namespace CoverRefine29

theorem eq_one_of_idem_unit {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e) (hu : IsUnit e) : e = 1 := by
  have : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have := hu.mul_left_cancel (this.trans (mul_zero e).symm)
  exact sub_eq_zero.mp this

end CoverRefine29

open CoverRefine29 in
theorem solution
    {S : Type} [CommRing S] {m : ℕ} (r : Fin m → S) (hr : Ideal.span (Set.range r) = ⊤)
    (k : Fin m → ℕ) (ε : ∀ a : Fin m, Fin (k a) → Localization.Away (r a))
    (hε₁ : ∀ a i, IsIdempotentElem (ε a i)) (hε₂ : ∀ a, ∑ i, ε a i = 1)
    (hε₃ : ∀ a i j, i ≠ j → ε a i * ε a j = 0) :
    ∃ (m' : ℕ) (t : Fin m' → S), Ideal.span (Set.range t) = ⊤ ∧
      ∀ b : Fin m', ∃ (a : Fin m) (i : Fin (k a)) (ρ : Localization.Away (r a) →+* Localization.Away (t b)),
        ρ.comp (algebraMap S (Localization.Away (r a))) = algebraMap S (Localization.Away (t b)) ∧
        ρ (ε a i) = 1 ∧ ∀ j : Fin (k a), j ≠ i → ρ (ε a j) = 0 := by
  classical

  let s : ∀ a : Fin m, Fin (k a) → S := fun a i => (IsLocalization.Away.sec (r a) (ε a i)).1
  let n : ∀ a : Fin m, Fin (k a) → ℕ := fun a i => (IsLocalization.Away.sec (r a) (ε a i)).2
  have hsec : ∀ a i, ε a i * algebraMap S (Localization.Away (r a)) (r a ^ n a i) =
      algebraMap S (Localization.Away (r a)) (s a i) := fun a i => IsLocalization.Away.sec_spec (r a) (ε a i)

  let ι := Σ a : Fin m, Fin (k a)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let t : Fin (Fintype.card ι) → S := fun b => r (e.symm b).1 * s (e.symm b).1 (e.symm b).2
  have ht : ∀ a i, t (e ⟨a, i⟩) = r a * s a i := fun a i => by
    show r (e.symm (e ⟨a, i⟩)).1 * s (e.symm (e ⟨a, i⟩)).1 (e.symm (e ⟨a, i⟩)).2 = r a * s a i
    rw [Equiv.symm_apply_apply]

  have hpow : ∀ a : Fin m, ∃ N : ℕ, r a ^ N ∈ Ideal.span (Set.range t) := by
    intro a
    set L := Localization.Away (r a) with hL
    set M : ℕ := ∑ i, n a i with hM
    have hle : ∀ i, n a i ≤ M := fun i => by
      rw [hM]; exact Finset.single_le_sum (f := fun i => n a i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h1 : ∀ i, ε a i * algebraMap S L (r a ^ M) = algebraMap S L (s a i * r a ^ (M - n a i)) := by
      intro i
      rw [map_mul, ← hsec a i, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel' (hle i)]
    have h2 : algebraMap S L (r a ^ M) = algebraMap S L (∑ i, s a i * r a ^ (M - n a i)) := by
      rw [map_sum, ← Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_mul, hε₂ a, one_mul]
    obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (r a)) L).mp h2
    obtain ⟨K, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
    refine ⟨K + M + 1, ?_⟩
    have : r a ^ (K + M + 1) = ∑ i, (r a * s a i) * (r a ^ K * r a ^ (M - n a i)) := by
      rw [pow_succ, pow_add, show r a ^ K * r a ^ M = r a ^ K * ∑ i, s a i * r a ^ (M - n a i) from hc',
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨e ⟨a, i⟩, ht a i⟩)

  have hspan : Ideal.span (Set.range t) = ⊤ := by
    choose N hN using hpow
    set Nmax := Finset.univ.sup N with hNmax
    have hNle : ∀ a, N a ≤ Nmax := fun a => Finset.le_sup (f := N) (Finset.mem_univ a)
    rw [eq_top_iff, ← Ideal.span_pow_eq_top (Set.range r) hr Nmax]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    show r a ^ Nmax ∈ Ideal.span (Set.range t)
    have : r a ^ Nmax = r a ^ (Nmax - N a) * r a ^ N a := by rw [← pow_add, Nat.sub_add_cancel (hNle a)]
    rw [this]
    exact Ideal.mul_mem_left _ _ (hN a)
  refine ⟨Fintype.card ι, t, hspan, fun b => ?_⟩
  set a := (e.symm b).1 with ha
  set i := (e.symm b).2 with hi
  have htb : t b = r a * s a i := rfl
  set L := Localization.Away (r a) with hL
  set T := Localization.Away (t b) with hT
  have hunit_t : IsUnit (algebraMap S T (t b)) := IsLocalization.Away.algebraMap_isUnit (t b)
  have hunit_rs : IsUnit (algebraMap S T (r a) * algebraMap S T (s a i)) := by
    rw [← map_mul, ← htb]; exact hunit_t
  have hunit_r : IsUnit (algebraMap S T (r a)) := isUnit_of_mul_isUnit_left hunit_rs
  have hunit_s : IsUnit (algebraMap S T (s a i)) := isUnit_of_mul_isUnit_right hunit_rs
  let ρ : L →+* T := IsLocalization.Away.lift (r a) (g := algebraMap S T) hunit_r
  have hρ : ∀ x : S, ρ (algebraMap S L x) = algebraMap S T x := fun x => IsLocalization.Away.lift_eq (r a) hunit_r x
  have hρcomp : ρ.comp (algebraMap S L) = algebraMap S T := RingHom.ext hρ

  have hρi : ρ (ε a i) = 1 := by
    apply eq_one_of_idem_unit ((hε₁ a i).map ρ)
    have h := congrArg ρ (hsec a i)
    rw [map_mul, hρ, hρ, map_pow] at h
    have hu : IsUnit (ρ (ε a i) * algebraMap S T (r a) ^ n a i) := by rw [h]; exact hunit_s
    exact isUnit_of_mul_isUnit_left hu
  refine ⟨a, i, ρ, hρcomp, hρi, fun j hj => ?_⟩
  rw [← mul_one (ρ (ε a j)), ← hρi, ← map_mul, hε₃ a j i hj, map_zero]
end S_Ideal_exists_span_eq_top_forall_exists_ringHom_localizationAway_idempotent_eq_one
end FermatProofs
section


open scoped BigOperators

theorem Ideal.exists_span_eq_top_forall_exists_ringHom_localizationAway_idempotent_eq_one
    {S : Type} [CommRing S] {m : ℕ} (r : Fin m → S) (hr : Ideal.span (Set.range r) = ⊤)
    (k : Fin m → ℕ) (ε : ∀ a : Fin m, Fin (k a) → Localization.Away (r a))
    (hε₁ : ∀ a i, IsIdempotentElem (ε a i)) (hε₂ : ∀ a, ∑ i, ε a i = 1)
    (hε₃ : ∀ a i j, i ≠ j → ε a i * ε a j = 0) :
    ∃ (m' : ℕ) (t : Fin m' → S), Ideal.span (Set.range t) = ⊤ ∧
      ∀ b : Fin m', ∃ (a : Fin m) (i : Fin (k a)) (ρ : Localization.Away (r a) →+* Localization.Away (t b)),
        ρ.comp (algebraMap S (Localization.Away (r a))) = algebraMap S (Localization.Away (t b)) ∧
        ρ (ε a i) = 1 ∧ ∀ j : Fin (k a), j ≠ i → ρ (ε a j) = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_span_eq_top_forall_exists_ringHom_localizationAway_idempotent_eq_one.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_cover_isReframe_inter_iso_of_isThetaAdapted_of_iso


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

universe u

namespace ThetaAdaptedReframeCover
namespace UnderlyingPolarisedPullback

theorem isPullback_toPolarisedAbelianScheme {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (Y : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) :
    PolarisedAbelianScheme.IsPullback φ X.toPolarisedAbelianScheme Y.toPolarisedAbelianScheme := by
  obtain ⟨gA, hg, hmul, hP, polarization_condition, -⟩ := h
  exact ⟨gA, hg, hmul, hP, polarization_condition⟩

end ThetaAdaptedReframeCover.UnderlyingPolarisedPullback

namespace ThetaAdaptedReframeCover

theorem H12_iso_of_isChangeOfFrame_smul
    {g N n : ℕ} {S : Type} [CommRing S] (X X₁ X₂ : FramedPolarisedAbelianScheme g N n S)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (u : S) (hu : IsUnit u)
    (h₁ : X.IsChangeOfFrame M X₁) (h₂ : X.IsChangeOfFrame (u • M) X₂) :
    FramedPolarisedAbelianScheme.Iso X₂ X₁ := by
  obtain ⟨P₁, h₁₁, h₁₂, rfl, hσ₁⟩ := h₁
  obtain ⟨P₂, h₂₁, h₂₂, rfl, hσ₂⟩ := h₂
  have hσ : ∀ i, P₂.σ i =
      ((X.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom u)) • P₁.σ i := by
    intro i
    rw [hσ₂ i, hσ₁ i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, smul_smul]
  exact AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_mk_of_iso_of_forall_sigma_eq_smul
    (⟨X.toPolarisedAbelianScheme, P₁, h₁₁, h₁₂⟩ : FramedPolarisedAbelianScheme g N n S)
    ⟨X.toPolarisedAbelianScheme, P₁, h₁₁, h₁₂⟩
    (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_refl _) P₂ h₂₁ h₂₂ _ ((hu.map _).map _) hσ

end ThetaAdaptedReframeCover

namespace ThetaAdaptedReframeCover
open AlgebraicGeometry.ThetaLevel ThetaAdaptedReframeCover.UnderlyingPolarisedPullback

theorem perPiece
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (X X' : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e) (hX' : X'.IsThetaAdapted δ e)
    {m : ℕ} (r : Fin m → S)
    (hloc : ∀ (j : Fin m) (wj : PolarisedAbelianScheme g (N + 1) n (Localization.Away (r j))),
        PolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X'.toPolarisedAbelianScheme wj →
        PolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X.toPolarisedAbelianScheme wj)
    (a : Fin m) :
    ∃ (Ya Ya' Xa : FramedPolarisedAbelianScheme g N n (Localization.Away (r a)))
      (k : ℕ) (ε : Fin k → Localization.Away (r a)) (γ : Fin k → (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)))
      (c : (Localization.Away (r a))ˣ),
      FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r a))) X Ya ∧
      FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r a))) X' Ya' ∧
      FramedPolarisedAbelianScheme.Iso Xa Ya' ∧
      (∀ l, IsIdempotentElem (ε l)) ∧ (∑ l, ε l = 1) ∧ (∀ l l', l ≠ l' → ε l * ε l' = 0) ∧
      Ya.IsChangeOfFrame (fun i j => ∑ l, ε l * (c : Localization.Away (r a)) *
          ((algebraMap S (Localization.Away (r a))).comp φB)
            ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ l)⁻¹).1)) i j)) Xa := by
  classical

  obtain ⟨Ya, hYa⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (algebraMap S (Localization.Away (r a))) X
  obtain ⟨Ya', hYa'⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (algebraMap S (Localization.Away (r a))) X'

  have hYaP := isPullback_toPolarisedAbelianScheme _ X Ya hYa
  have hYa'P := hloc a Ya'.toPolarisedAbelianScheme (isPullback_toPolarisedAbelianScheme _ X' Ya' hYa')

  obtain ⟨eA, heA, hmul, hP, ⟨ψ⟩⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_iso_nonempty_pullback_pol_iso_of_isPullback_of_isPullback (algebraMap S (Localization.Away (r a))) X.toPolarisedAbelianScheme
      Ya.toPolarisedAbelianScheme Ya'.toPolarisedAbelianScheme hYaP hYa'P

  obtain ⟨Pa, -, hto, h₁, h₂⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_sigma_eq_app_unit_and_toProj_eq_comp_of_iso eA heA ψ Ya'.frame Ya'.frame_isClosedImmersion Ya'.frame_basis

  have hIso : FramedPolarisedAbelianScheme.Iso
      (⟨Ya.toPolarisedAbelianScheme, Pa, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n _) Ya' :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_mk_of_iso_hom_comp_toProj_eq Ya.toPolarisedAbelianScheme Ya' eA heA hmul hP ψ Pa h₁ h₂ hto

  have hζS : (φB ζ) ^ (N + 1) = 1 := by rw [← map_pow, hζ, map_one]
  have hζSu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (φB ζ) ^ j) := fun j hj hj' => by
    simpa using (hζu j hj hj').map φB
  have hYa_ad : Ya.IsThetaAdapted δ e := AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isPullback δ e _ (φB ζ) hζS hζSu X Ya hYa hX
  have hYa'_ad : Ya'.IsThetaAdapted δ e := AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_isPullback δ e _ (φB ζ) hζS hζSu X' Ya' hYa' hX'
  have hXa_ad : FramedPolarisedAbelianScheme.IsThetaAdapted δ e
      (⟨Ya.toPolarisedAbelianScheme, Pa, h₁, h₂⟩ : FramedPolarisedAbelianScheme g N n _) :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_iso δ e Ya' _ (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_symm _ _ hIso) hYa'_ad
  obtain ⟨F, hF⟩ := hYa_ad
  obtain ⟨F', hF'⟩ := hXa_ad

  obtain ⟨k, ε, γ, c, hε₁, hε₂, hε₃, hLG⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_idempotents_gam_units_schrodingerFrame_sigma_eq
      g N n δ hδd e B hd ζ hζ hζu ω hω hint ((algebraMap S (Localization.Away (r a))).comp φB) Ya F F'

  have hre := AlgebraicGeometry.FramedPolarisedAbelianScheme.isChangeOfFrame_mk_of_forall_eq_sum_baseScalar_smul_pullbackLocalSection e Ya Pa h₁ h₂ F.σ F'.σ hF hF' _ hLG
  exact ⟨Ya, Ya', ⟨Ya.toPolarisedAbelianScheme, Pa, h₁, h₂⟩, k, ε, γ, c, hYa, hYa', hIso, hε₁, hε₂, hε₃, hre⟩

end ThetaAdaptedReframeCover

open AlgebraicGeometry.ThetaLevel ThetaAdaptedReframeCover ThetaAdaptedReframeCover.UnderlyingPolarisedPullback in
theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : B))
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (X X' : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e) (hX' : X'.IsThetaAdapted δ e)
    (hiso : PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme) :
    ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
      (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
      FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
      FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
      ∃ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∀ Y'' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j)),
        Y.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map ((algebraMap S (Localization.Away (r j))).comp φB)) Y'' →
        FramedPolarisedAbelianScheme.Iso Y'' Y' := by
  classical

  obtain ⟨m, r, hr, hloc⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_cover_isPullback_of_isPullback_of_iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme hiso

  choose Ya Ya' Xa k ε γ c hYa hYa' hXa hε₁ hε₂ hε₃ hre using
    fun a => ThetaAdaptedReframeCover.perPiece g N n δ hδd e B hd ζ hζ hζu ω hω hint φB X X' hX hX' r hloc a

  obtain ⟨m', t, ht, href⟩ := Ideal.exists_span_eq_top_forall_exists_ringHom_localizationAway_idempotent_eq_one r hr k ε hε₁ hε₂ (fun a i j h => hε₃ a i j h)
  refine ⟨m', t, ht, fun b Y Y' hY hY' => ?_⟩
  obtain ⟨a, i, ρ, hρ, hρ1, hρ0⟩ := href b
  refine ⟨γ a i, fun Y'' hY'' => ?_⟩

  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) (Localization.Away (t b)) :=
    (Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ a i)⁻¹).1)).map ((algebraMap S (Localization.Away (t b))).comp φB)
    with hM
  have hW : Matrix.map (fun i' j' => ∑ l, ε a l * (c a : Localization.Away (r a)) *
        ((algebraMap S (Localization.Away (r a))).comp φB)
          ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ a l)⁻¹).1)) i' j')) ρ =
      ρ (c a) • M := by
    ext i' j'
    have hρ' : ∀ y : S, ρ (algebraMap S (Localization.Away (r a)) y) = algebraMap S (Localization.Away (t b)) y :=
      fun y => by rw [← RingHom.comp_apply, hρ]
    simp only [Matrix.map_apply, Matrix.smul_apply, hM, smul_eq_mul, map_sum, map_mul, RingHom.comp_apply, hρ']
    rw [Fintype.sum_eq_single i (fun l hl => by rw [hρ0 l hl, zero_mul, zero_mul]), hρ1, one_mul]

  obtain ⟨Z, hZ⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback ρ (Ya a)
  obtain ⟨Z', hZ'⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback ρ (Ya' a)
  have hMu' : IsUnit M := by
    have hB : IsUnit (Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ a i)⁻¹).1)) := by
      rw [Matrix.isUnit_transpose]
      exact (ThetaLevel.isIntertwiner_inter δ (N + 1) B ω e ((γ a i)⁻¹).1 (hint (γ a i)⁻¹)).1
    exact hB.map ((algebraMap S (Localization.Away (t b))).comp φB).mapMatrix
  have hMu : IsUnit (ρ (c a) • M) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
    exact (((c a).isUnit.map ρ).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hMu')
  obtain ⟨Zp, hZp⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame Z (ρ (c a) • M) hMu
  have hyp358 : FramedPolarisedAbelianScheme.IsPullback ρ (Xa a) Zp := by
    have := AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_of_isChangeOfFrame ρ _ (Ya a) (Xa a) Z Zp hZ (hre a) (by rw [hW]; exact hZp)
    exact this

  have hZX : FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (t b))) X Z := by
    rw [← hρ]; exact AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_comp _ ρ X (Ya a) Z (hYa a) hZ
  have hZ'X' : FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (t b))) X' Z' := by
    rw [← hρ]; exact AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_comp _ ρ X' (Ya' a) Z' (hYa' a) hZ'
  have iZY : FramedPolarisedAbelianScheme.Iso Z Y := AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ X Z Y hZX hY
  have iZ'Y' : FramedPolarisedAbelianScheme.Iso Z' Y' := AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ X' Z' Y' hZ'X' hY'

  have iZpZ' : FramedPolarisedAbelianScheme.Iso Zp Z' :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_iso_of_isPullback_of_isPullback ρ (Xa a) (Ya' a) Zp Z' (hXa a) hyp358 hZ'

  obtain ⟨Z₁, hZ₁⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame Z M hMu'
  have iZ₁Y'' : FramedPolarisedAbelianScheme.Iso Z₁ Y'' := AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_iso_of_isChangeOfFrame M Z Y Z₁ Y'' iZY hZ₁ hY''
  have iZpZ₁ : FramedPolarisedAbelianScheme.Iso Zp Z₁ :=
    H12_iso_of_isChangeOfFrame_smul Z Z₁ Zp M (ρ (c a)) ((c a).isUnit.map ρ) hZ₁ hZp

  exact AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_trans _ _ _ (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_symm _ _ iZ₁Y'')
    (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_trans _ _ _ (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_symm _ _ iZpZ₁) (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_trans _ _ _ iZpZ' iZ'Y'))
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_cover_isReframe_inter_iso_of_isThetaAdapted_of_iso
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_cover_isChangeOfFrame_inter_iso_of_isThetaAdapted_of_iso
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (ω : B) (hω : ω ^ 2 = ζ)
    (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : B))
    (hint : ∀ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) B, ThetaLevel.IsIntertwiner δ (N + 1) B ω e γ.1 U)
    {S : Type} [CommRing S] (φB : B →+* S)
    (X X' : FramedPolarisedAbelianScheme g N n S) (hX : X.IsThetaAdapted δ e) (hX' : X'.IsThetaAdapted δ e)
    (hiso : PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme) :
    ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
      (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
      FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
      FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
      ∃ γ : (ThetaLevel.Heis.Gam (δ := δ) (d := N + 1)), ∀ Y'' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j)),
        Y.IsChangeOfFrame ((Matrix.transpose (ThetaLevel.inter δ (N + 1) B ω e ((γ)⁻¹).1)).map ((algebraMap S (Localization.Away (r j))).comp φB)) Y'' →
        FramedPolarisedAbelianScheme.Iso Y'' Y' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_cover_isReframe_inter_iso_of_isThetaAdapted_of_iso.solution
end
