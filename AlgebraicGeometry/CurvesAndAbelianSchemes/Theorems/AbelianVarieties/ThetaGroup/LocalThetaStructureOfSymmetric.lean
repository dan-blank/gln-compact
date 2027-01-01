import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ClosedImmersionOfSectionBasis
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfLinearCombination
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.FrameBasis
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.SchrodingerFrameOfRootedSymmetric
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.ExistsPullbackUniverse
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.QuasiProjectiveRepresentability
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.RosatiCompatibleBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialPullbackFst
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.ExistsPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackRespectsIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianDiscreteRosatiCompatibleOfGenericFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianInfinitesimalPointsTorsion
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_sigma_eq_isClosedImmersion_of_isSectionBasis

attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

noncomputable section

namespace FrameFromBasis31

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (𝓛 : X.Modules)

abbrev cst (s : S) : Γ(X, ⊤) :=
  (f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom s)

abbrev IsLocalFrame₂ (s : Γ(𝓛, ⊤)) (W : X.Opens) : Prop :=
  ∀ V : X.Opens, V ≤ W →
    Function.Bijective fun g : Γ(X, V) => g • (𝓛.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s : Γ(𝓛, V))

theorem isLocalFrame₂_of_isFrameOn {s : Γ(𝓛, ⊤)} {W : X.Opens} (h : Scheme.Modules.IsFrameOn s W) :
    IsLocalFrame₂ 𝓛 s W :=
  fun V hV => h le_top hV

theorem exists_cover {N : ℕ} (σ : Fin (N + 1) → Γ(𝓛, ⊤)) (hσ : Scheme.Modules.IsSectionBasis f 𝓛 σ)
    {M : ℕ} (𝔔 : Scheme.Modules.ProjPresentation 𝓛 f M) :
    ∃ W : Fin (N + 1) → X.Opens, iSup W = ⊤ ∧ ∀ (i : Fin (N + 1)) (V : X.Opens), V ≤ W i →
      Function.Bijective fun g : Γ(X, V) =>
        g • (𝓛.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ i) : Γ(𝓛, V)) := by
  refine ⟨fun i => ⨆ (W : X.Opens) (_ : IsLocalFrame₂ 𝓛 (σ i) W), W, ?_, ?_⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨k, U₀, hxU₀, hk⟩ := 𝔔.exists_mem_isFrameOn x

    obtain ⟨a, ha⟩ := hσ.2 (𝔔.σ k)
    have hk' := isLocalFrame₂_of_isFrameOn 𝓛 hk
    rw [← ha] at hk'
    obtain ⟨j, W, hxW, hW⟩ := Scheme.Modules.exists_frame_of_frame_sum_smul 𝓛
      (fun j => cst f (a j)) σ x ⟨U₀, hxU₀, hk'⟩
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, TopologicalSpace.Opens.mem_iSup.2 ⟨W, TopologicalSpace.Opens.mem_iSup.2 ⟨hW, hxW⟩⟩⟩
  · intro i V hV
    apply Scheme.Modules.bijective_smul_of_forall_exists_bijective_smul 𝓛 (σ i) V
    intro x hx
    obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.1 (hV hx)
    obtain ⟨hPW, hxW⟩ := TopologicalSpace.Opens.mem_iSup.1 hW
    exact ⟨W, hxW, hPW⟩

end FrameFromBasis31

end

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_projPresentation_sigma_eq_isClosedImmersion_of_isSectionBasis
    {S : Type u} [CommRing S] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S))
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    {N : ℕ} (σ : Fin (N + 1) → Γ(𝓛, ⊤)) (hσ : Scheme.Modules.IsSectionBasis f 𝓛 σ) :
    ∃ 𝔓 : Scheme.Modules.ProjPresentation 𝓛 f N, 𝔓.σ = σ ∧ IsClosedImmersion 𝔓.toProj := by
  obtain ⟨M, 𝔔, hQ⟩ := hva
  obtain ⟨W, hW, hfr⟩ := FrameFromBasis31.exists_cover f 𝓛 σ hσ 𝔔
  obtain ⟨𝔓, hPσ, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top f 𝓛 N σ W hW hfr
  refine ⟨𝔓, hPσ, ?_⟩
  exact Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_isSectionBasis_of_closedImmersionBySections
    ⟨M, 𝔔, hQ⟩ 𝔓 (by rw [hPσ]; exact hσ)
end S_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_sigma_eq_isClosedImmersion_of_isSectionBasis
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_isThetaAdapted_of_schrodingerFrame


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation GoodReductionJacobian.RelativeGroupLaw

open scoped BigOperators TensorProduct

universe u

noncomputable section

namespace PolarisedAbelianSchemeBaseChange

attribute [local simp] FermatProofs.CerednikDrinfeldTangentDimension.TangentDimBody.castBase_coe

open FermatProofs.CerednikDrinfeldTangentDimension.TangentDimBody (castBase)
theorem nsmul_castPt {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {s s' : T ⟶ Spec (CommRingCat.of R)} (h : s = s') (m : ℕ) (P : SchemeHomOver s f) :
    L.nsmul s' m (castBase h P) = castBase h (L.nsmul s m P) := by
  subst h; rfl

theorem one_castPt {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {s s' : T ⟶ Spec (CommRingCat.of R)} (h : s = s') :
    L.one s' = castBase h (L.one s) := by
  subst h; rfl

theorem finComb_castPt {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {s s' : T ⟶ Spec (CommRingCat.of R)} (h : s = s') {m : ℕ} (x : Fin m → SchemeHomOver s f) (c : Fin m → ℕ) :
    L.finComb s' (fun i => castBase h (x i)) c = castBase h (L.finComb s x c) := by
  subst h; rfl

section Main

variable {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S') {g d n : ℕ} (X : PolarisedAbelianScheme g d n S)

abbrev ι : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom φ)

abbrev f' : baseChangeScheme (ι φ) X.f ⟶ Spec (CommRingCat.of S') := baseChangeStr (ι φ) X.f

abbrev gA : baseChangeScheme (ι φ) X.f ⟶ X.A := pullback.fst X.f (ι φ)

def QP (i : Fin (2 * g)) : SchemeHomOver (𝟙 _ ≫ ι φ) X.f :=
  GoodReductionJacobian.schemeHomOverComp (ι φ) (by simp) (X.P i)

@[scoped simp] theorem baseChangedTorsionPoint_coe (i : Fin (2 * g)) : (QP φ X i).1 = ι φ ≫ (X.P i).1 := rfl

def P' (i : Fin (2 * g)) : SchemeHomOver (𝟙 (Spec (CommRingCat.of S'))) (f' φ X) :=
  baseChangePointOfBase (ι φ) (QP φ X i)

@[scoped simp] theorem toBase_P' (i : Fin (2 * g)) : baseChangePointToBase (ι φ) (P' φ X i) = QP φ X i :=
  baseChangePointToBase_ofBase _ _

theorem pullbackPoint_comp_projection (i : Fin (2 * g)) : (P' φ X i).1 ≫ gA φ X = ι φ ≫ (X.P i).1 :=
  congrArg Subtype.val (toBase_P' φ X i)

theorem geom_base_eq {k : Type u} [Field k] (sk : S' →+* k) :
    Spec.map (CommRingCat.ofHom sk) ≫ ι φ = Spec.map (CommRingCat.ofHom (sk.comp φ)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem geom_P' {k : Type u} [Field k] (sk : S' →+* k) (i : Fin (2 * g)) :
    castBase (geom_base_eq φ sk) (baseChangePointToBase (ι φ)
      (GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom sk)) (Category.comp_id _) (P' φ X i))) =
      GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (sk.comp φ))) (Category.comp_id _) (X.P i) :=
  _root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback_univ.PolarisedUniversalBaseChange.geom_P' φ X sk i

theorem h0_baseChange (k : Type u) [Field k] [IsAlgClosed k] (sk : S' →+* k) :
    Scheme.Modules.geomFibreH0Finrank (f' φ X) ((Scheme.Modules.pullback (gA φ X)).obj X.pol) k sk =
      Scheme.Modules.geomFibreH0Finrank X.f X.pol k (sk.comp φ) :=
  (Scheme.Modules.geomFibreH0Finrank_comp_eq_of_isPullback_of_iso φ X.f (f' φ X) (gA φ X)
    (IsPullback.of_hasPullback X.f (ι φ)) X.pol _ ⟨Iso.refl _⟩ k sk).symm

open FermatProofs.CerednikDrinfeldTangentDimension.TangentDimBody (castBase_injective)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback.PolarisedSchemeBaseChange (toBase_finComb toBase_nsmul)
private def _root_.PolarisedAbelianSchemeBaseChange.baseChange : PolarisedAbelianScheme g d n S' where
  A := baseChangeScheme (ι φ) X.f
  f := f' φ X
  L := X.L.baseChange (ι φ)
  comm := RelativeGroupLaw.IsCommutative.baseChange (ι φ) X.comm
  bundle := AbelianSchemePropertyBundle.of_isPullback X.bundle (IsPullback.of_hasPullback X.f (ι φ))
  dim_fibre := by
    haveI : Smooth X.f := X.bundle.smooth
    exact topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected φ X.f X.bundle.connectedFibres g X.dim_fibre
  P := P' φ X
  P_torsion := fun i => by
    apply (baseChangePointEquiv (ι φ) (𝟙 _)).injective
    change baseChangePointToBase (ι φ) _ = baseChangePointToBase (ι φ) _
    rw [toBase_nsmul, baseChangePointToBase_one, toBase_P']
    have h := congrArg (GoodReductionJacobian.schemeHomOverComp (ι φ) (by simp : ι φ ≫ 𝟙 _ = 𝟙 _ ≫ ι φ)) (X.P_torsion i)
    rw [X.L.nsmul_natural, X.L.one_natural] at h
    exact h
  P_indep := fun k _ _ sk c c' hcc' => by
    apply X.P_indep k (sk.comp φ) c c'
    have h := congrArg (fun Q => castBase (geom_base_eq φ sk) (baseChangePointToBase (ι φ) Q)) hcc'
    simp only [toBase_finComb, ← finComb_castPt, geom_P'] at h
    exact h
  P_span := fun k _ _ sk Q hQ => by

    have hQ' : X.L.nsmul (Spec.map (CommRingCat.ofHom (sk.comp φ))) n
        (castBase (geom_base_eq φ sk) (baseChangePointToBase (ι φ) Q)) =
        X.L.one (Spec.map (CommRingCat.ofHom (sk.comp φ))) := by
      rw [nsmul_castPt, ← toBase_nsmul, hQ, baseChangePointToBase_one, ← one_castPt]
    obtain ⟨c, hc⟩ := X.P_span k (sk.comp φ) _ hQ'
    refine ⟨c, ?_⟩
    apply (baseChangePointEquiv (ι φ) _).injective
    apply castBase_injective (geom_base_eq φ sk)
    change castBase _ (baseChangePointToBase (ι φ) _) = castBase _ (baseChangePointToBase (ι φ) _)
    rw [← hc, toBase_finComb, ← finComb_castPt]
    simp only [geom_P']
  pol := (Scheme.Modules.pullback (gA φ X)).obj X.pol
  pol_isInvertible := X.pol_isInvertible.pullback (gA φ X)
  pol_veryAmple := by
    obtain ⟨N, 𝔓, h𝔓⟩ := X.pol_veryAmple
    letI : Algebra S S' := φ.toAlgebra
    have sq : IsPullback (gA φ X) (f' φ X) X.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) :=
      IsPullback.of_hasPullback X.f (ι φ)
    obtain ⟨𝔓', -, -, hsq⟩ := Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback sq 𝔓
    exact ⟨N, 𝔓', MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq h𝔓⟩
  pol_finrank := fun k _ _ sk => by
    rw [h0_baseChange φ X k sk]
    exact X.pol_finrank k (sk.comp φ)

p2m_export "PolarisedAbelianSchemeBaseChange" "baseChange"

theorem isPullback_baseChange : PolarisedAbelianScheme.IsPullback φ X (baseChange φ X) := by
  refine ⟨gA φ X, IsPullback.of_hasPullback X.f (ι φ), ?_, pullbackPoint_comp_projection φ X, ⟨Iso.refl _⟩⟩
  intro T t' x y
  exact congrArg Subtype.val (baseChangePointToBase_mul (ι φ) X.L t' x y)

theorem baseChange_hmul (hg : IsPullback (gA φ X) (baseChange φ X).f X.f (Spec.map (CommRingCat.ofHom φ)))
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' (baseChange φ X).f) :
    ((baseChange φ X).L.mul t' x y).1 ≫ gA φ X =
      (X.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨x.1 ≫ gA φ X, (baseChangePointToBase (ι φ) x).2⟩
        ⟨y.1 ≫ gA φ X, (baseChangePointToBase (ι φ) y).2⟩).1 :=
  congrArg Subtype.val (baseChangePointToBase_mul (ι φ) X.L t' x y)

end Main

end PolarisedAbelianSchemeBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_isThetaAdapted_of_schrodingerFrame.PolarisedAbelianSchemeBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_isThetaAdapted_of_schrodingerFrame.PolarisedAbelianSchemeBaseChange"

noncomputable section

namespace C10

variable {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
  {R : Type} [CommRing R] (R' : Type) [CommRing R'] [Algebra R R']
  (u : PolarisedAbelianScheme g (N + 1) n R)
  (F : Polarisation.SchrodingerFrame u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap R R'))) δ)

abbrev ub : PolarisedAbelianScheme g (N + 1) n R' := PolarisedAbelianSchemeBaseChange.baseChange (algebraMap R R') u

def σf : Fin (N + 1) → Γ((ub R' u).pol, ⊤) := fun i => F.σ (e i)

theorem σf_apply (i : Fin (N + 1)) : σf δ e R' u F i = F.σ (e i) := rfl

theorem appLE_top_eq : ((ub R' u).f.appLE ⊤ ⊤ le_top) = (ub R' u).f.appTop := by
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]

theorem isSectionBasis_σf : Scheme.Modules.IsSectionBasis (ub R' u).f (ub R' u).pol (σf δ e R' u F) := by
  change Function.Bijective _
  have hre : (fun c : Fin (N + 1) → R' =>
      ∑ i, (((ub R' u).f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (c i))) • σf δ e R' u F i) =
      (fun c : ((i : Fin g) → ZMod (δ i)) → R' =>
        ∑ h, Polarisation.baseScalar u.f (AlgebraicGeometry.Scheme.specOver R') (c h) • F.σ h) ∘ (fun c => c ∘ e.symm) := by
    funext c
    simp only [Function.comp_apply, σf_apply, appLE_top_eq]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [hre]
  exact F.basis.comp (e.symm.arrowCongr (Equiv.refl R')).symm.bijective

def X' (𝔓 : Scheme.Modules.ProjPresentation (ub R' u).pol (ub R' u).f N) (h𝔓σ : 𝔓.σ = σf δ e R' u F)
    (h𝔓c : IsClosedImmersion 𝔓.toProj) : FramedPolarisedAbelianScheme g N n R' where
  toPolarisedAbelianScheme := ub R' u
  frame := 𝔓
  frame_isClosedImmersion := h𝔓c
  frame_basis := by rw [h𝔓σ]; exact isSectionBasis_σf δ e R' u F

abbrev b : pullback (ub R' u).f (𝟙 (Spec (CommRingCat.of R'))) ⟶ pullback u.f (AlgebraicGeometry.Scheme.specOver R') :=
  pullback.fst (ub R' u).f (𝟙 (Spec (CommRingCat.of R')))

open FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isImmersion_proj_represents_embedded_of_isNoetherianRing.HNSol.HilbertEmbeddingData (specMap_id_eq)
theorem hb₂ : b R' u ≫ pullback.snd u.f (AlgebraicGeometry.Scheme.specOver R') =
    pullback.snd (ub R' u).f (𝟙 _) ≫ Spec.map (CommRingCat.ofHom (RingHom.id R')) := by
  rw [specMap_id_eq]
  exact pullback.condition

theorem hr : Spec.map (CommRingCat.ofHom (RingHom.id R')) ≫ AlgebraicGeometry.Scheme.specOver R' = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
  rw [specMap_id_eq]

theorem b_app_baseScalar (r : R') :
    (b R' u).app ⊤ (Polarisation.baseScalar u.f (AlgebraicGeometry.Scheme.specOver R') r) = Polarisation.baseScalar (ub R' u).f (𝟙 _) r := by
  simp only [Polarisation.baseScalar]
  change ((pullback.snd u.f (AlgebraicGeometry.Scheme.specOver R')).appTop ≫ (b R' u).appTop) _ = _
  rw [← Scheme.Hom.comp_appTop, hb₂, specMap_id_eq, Category.comp_id]

theorem isThetaAdapted (𝔓 : Scheme.Modules.ProjPresentation (ub R' u).pol (ub R' u).f N) (h𝔓σ : 𝔓.σ = σf δ e R' u F)
    (h𝔓c : IsClosedImmersion 𝔓.toProj) : (X' δ e R' u F 𝔓 h𝔓σ h𝔓c).IsThetaAdapted δ e := by

  obtain ⟨β, -, hβact, -, -⟩ :=
    AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (algebraMap R R')
      u.L (ub R' u).L (pullback.fst u.f (AlgebraicGeometry.Scheme.specOver R')) (IsPullback.of_hasPullback u.f (AlgebraicGeometry.Scheme.specOver R'))
      (fun t'' x y => PolarisedAbelianSchemeBaseChange.baseChange_hmul (algebraMap R R') u (IsPullback.of_hasPullback u.f (AlgebraicGeometry.Scheme.specOver R')) t'' x y)
      u.pol (ub R' u).pol (AlgebraicGeometry.Scheme.specOver R') (𝟙 _) (RingHom.id R') (hr R') (b R' u) rfl (hb₂ R' u) (Iso.refl _)

  let σ' : ((i : Fin g) → ZMod (δ i)) → Γ((Scheme.Modules.pullback (b R' u)).obj (ub R' u).pol, ⊤) :=
    fun h => Scheme.Modules.pullbackLocalSection (b R' u) (F.σ h)
  have hσ' : ∀ i : Fin (N + 1), σ' (e i) =
      (Scheme.Modules.pullbackLocalSection (pullback.fst (X' δ e R' u F 𝔓 h𝔓σ h𝔓c).f (𝟙 (Spec (CommRingCat.of R'))))
        ((X' δ e R' u F 𝔓 h𝔓σ h𝔓c).frame.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst (X' δ e R' u F 𝔓 h𝔓σ h𝔓c).f (𝟙 (Spec (CommRingCat.of R'))))).obj
            (X' δ e R' u F 𝔓 h𝔓σ h𝔓c).pol, (pullback.fst (X' δ e R' u F 𝔓 h𝔓σ h𝔓c).f (𝟙 (Spec (CommRingCat.of R')))) ⁻¹ᵁ ⊤)) := by
    intro i
    change σ' (e i) = Scheme.Modules.pullbackLocalSection (b R' u) (𝔓.σ i)
    rw [h𝔓σ]
    rfl
  have hact : ∀ (θ : ThetaPt u.f u.L u.pol (AlgebraicGeometry.Scheme.specOver R')) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (AlgebraicGeometry.Scheme.specOver R'))).obj u.pol, ⊤)),
      (β θ).act (Scheme.Modules.pullbackLocalSection (b R' u) s) = Scheme.Modules.pullbackLocalSection (b R' u) (θ.act s) := by
    intro θ s
    have h := hβact θ s
    simp at h
    exact h
  refine ⟨{ σ := σ'
            basis := ?_
            lift := fun h => β (F.lift h)
            dualLift := fun χ => β (F.dualLift χ)
            lift_act := ?_
            dualLift_act := ?_ }, hσ'⟩
  · exact AlgebraicGeometry.FramedPolarisedAbelianScheme.bijective_sum_baseScalar_smul_of_eq_pullbackLocalSection_frame
      δ e (X' δ e R' u F 𝔓 h𝔓σ h𝔓c) σ' hσ'
  · intro h h'
    change (β (F.lift h)).act (Scheme.Modules.pullbackLocalSection (b R' u) (F.σ h')) =
      Scheme.Modules.pullbackLocalSection (b R' u) (F.σ (h + h'))
    rw [hact, F.lift_act]
  · intro χ h
    change (β (F.dualLift χ)).act (Scheme.Modules.pullbackLocalSection (b R' u) (F.σ h)) = _
    rw [hact, F.dualLift_act, Scheme.Modules.pullbackLocalSection_smul, b_app_baseScalar]
    try rfl

include F in

theorem _root_.AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isPullback_isThetaAdapted_of_schrodingerFrame : ∃ X' : FramedPolarisedAbelianScheme g N n R',
    PolarisedAbelianScheme.IsPullback (algebraMap R R') u X'.toPolarisedAbelianScheme ∧ X'.IsThetaAdapted δ e := by
  obtain ⟨𝔓, h𝔓σ, h𝔓c⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_projPresentation_sigma_eq_isClosedImmersion_of_isSectionBasis
      (ub R' u).f (ub R' u).pol (ub R' u).pol_isInvertible (ub R' u).pol_veryAmple (σf δ e R' u F) (isSectionBasis_σf δ e R' u F)
  exact ⟨X' δ e R' u F 𝔓 h𝔓σ h𝔓c, PolarisedAbelianSchemeBaseChange.isPullback_baseChange (algebraMap R R') u, isThetaAdapted δ e R' u F 𝔓 h𝔓σ h𝔓c⟩

end C10
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_isThetaAdapted_of_schrodingerFrame.PolarisedAbelianSchemeBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_isThetaAdapted_of_schrodingerFrame.PolarisedAbelianSchemeBaseChange"

end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_isThetaAdapted_of_schrodingerFrame
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isSymmetric_of_isPullback


attribute [local instance] MvPolynomial.gradedAlgebra

open scoped TensorProduct BigOperators
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u v

noncomputable section

namespace MumfordBundleBaseChange

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}

theorem inv_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {s s' : T ⟶ Spec (CommRingCat.of S)} (hs : s = s')
    (P : SchemeHomOver s f) (Q : SchemeHomOver s' f) (hPQ : P.1 = Q.1) : (L.inv s P).1 = (L.inv s' Q).1 := by
  subst hs; cases Subtype.ext hPQ; rfl

variable {S' : Type u} [CommRing S'] {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of S')}

attribute [local simp] FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.pushAlong_val

section Hom

variable (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
  (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
  (hom : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ u =
      (L.mul (t' ≫ ψ)
        ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, Q.2]⟩).1)

open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (pushAlong)
open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (pushHom)
include hom in
theorem pushAlong_inv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') :
    pushAlong ψ u hu t' (L'.inv t' P) = L.inv (t' ≫ ψ) (pushAlong ψ u hu t' P) := by
  let := L'.pointGroup t'
  let := L.pointGroup (t' ≫ ψ)
  exact map_inv (pushHom L L' ψ u hu hom t') P

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing.SmoothDimOverLocalRing (inv_natural)
include hom in

theorem negMor_comp : negMor f' L' ≫ u = u ≫ negMor f L := by
  have h1 : negMor f' L' ≫ u = (L.inv _ (pushAlong ψ u hu f' (idPt f'))).1 := by
    change (pushAlong ψ u hu f' (L'.inv f' (idPt f'))).1 = _
    rw [pushAlong_inv L L' ψ u hu hom]
  have h2 : u ≫ negMor f L = (L.inv (u ≫ f) (GoodReductionJacobian.schemeHomOverComp u rfl (idPt f))).1 := by
    change (GoodReductionJacobian.schemeHomOverComp u rfl (L.inv f (idPt f))).1 = _
    rw [inv_natural]
  rw [h1, h2]
  exact inv_val_congr L hu.symm _ _ (by simp [idPt])

open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (locIsoOnBase_of_iso)
include hom in

theorem isSymmetric_of_comm (𝓛 : A.Modules) (hs : IsSymmetric f L 𝓛) :
    IsSymmetric f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  have h1 : LocIsoOnBase f' ((Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (negMor f L)).obj 𝓛))
      ((Scheme.Modules.pullback u).obj 𝓛) :=
    AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq (g := f) f' u ψ hu hs
  have e : (Scheme.Modules.pullback (negMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (negMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (negMor f' L') u).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (negMor_comp L L' ψ u hu hom)).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp u (negMor f L)).app 𝓛).symm
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence f').trans (locIsoOnBase_of_iso f' e) h1

end Hom

end MumfordBundleBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isSymmetric_of_isPullback.MumfordBundleBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isSymmetric_of_isPullback.MumfordBundleBaseChange"

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.isSymmetric_of_isPullback
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u u') (hu : Polarisation.IsSymmetric u.f u.L u.pol) :
    Polarisation.IsSymmetric u'.f u'.L u'.pol := by
  obtain ⟨gA, hg, hmul, -, ⟨e⟩⟩ := h
  have h1 : Polarisation.IsSymmetric u'.f u'.L ((Scheme.Modules.pullback gA).obj u.pol) :=
    MumfordBundleBaseChange.isSymmetric_of_comm u.L u'.L (Spec.map (CommRingCat.ofHom φ)) gA hg.w (fun T t' P Q => hmul t' P Q) u.pol hu
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence u'.f).trans
    (FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.locIsoOnBase_of_iso u'.f ((Scheme.Modules.pullback (negMor u'.f u'.L)).mapIso e.symm))
    ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence u'.f).trans h1 (FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.locIsoOnBase_of_iso u'.f e))
end S_AlgebraicGeometry_PolarisedAbelianScheme_isSymmetric_of_isPullback
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback


attribute [local instance] MvPolynomial.gradedAlgebra

open scoped TensorProduct BigOperators
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u v

noncomputable section

namespace MumfordBundleBaseChange

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}

variable {S' : Type u} [CommRing S'] {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of S')}

attribute [local simp] FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.pushAlong_val

section Hom

variable (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
  (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
  (hom : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ u =
      (L.mul (t' ≫ ψ)
        ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, Q.2]⟩).1)

open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (pushAlong)
include hom in
theorem pushAlong_one {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    pushAlong ψ u hu t' (L'.one t') = L.one (t' ≫ ψ) :=
  _root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing.SymmetricBundlePullbackTransport.pushAlong_one L L' ψ u hu hom t'

open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (one_val_comp)
end Hom

end MumfordBundleBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback.MumfordBundleBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback.MumfordBundleBaseChange"

namespace PolarisationTypeBaseChange

theorem specMap_comp' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : B →+* C) (b : A →+* B) :
    Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom b) = Spec.map (CommRingCat.ofHom (a.comp b)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

variable {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}

theorem memKernel_congr (L : RelativeGroupLaw S f) (𝓛 : A.Modules) {R : Type} [CommRing R]
    {t t' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)} (h : t = t')
    (x : SchemeHomOver t f) (x' : SchemeHomOver t' f) (hx : x.1 = x'.1) :
    MemKernel f L 𝓛 t x ↔ MemKernel f L 𝓛 t' x' := by
  subst h
  obtain ⟨x, hx0⟩ := x; obtain ⟨x', hx1⟩ := x'
  simp only at hx
  subst hx
  rfl

end PolarisationTypeBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback.MumfordBundleBaseChange"

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.isOfType_of_isPullback
    {g d n : ℕ} (δ : Fin g → ℕ) {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u u') (hu : PolarisedAbelianScheme.IsOfType δ u) :
    PolarisedAbelianScheme.IsOfType δ u' := by
  classical
  obtain ⟨gA, hg, hmul, -, ⟨epol⟩⟩ := h
  obtain ⟨S₁, _, _, hff, het, x, ⟨hx0, hxadd⟩, hdist, hK⟩ := hu
  let algS' : Algebra S S' := φ.toAlgebra
  have := hff
  have := het
  let ι : S₁ →+* S' ⊗[S] S₁ := (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S₁)).toRingHom
  have hbase : (algebraMap S' (S' ⊗[S] S₁)).comp φ = ι.comp (algebraMap S S₁) := by
    ext s
    change algebraMap S' (S' ⊗[S] S₁) (algebraMap S S' s) =
      Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S₁) (algebraMap S S₁ s)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hbase' : Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₁))) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [PolarisationTypeBaseChange.specMap_comp', PolarisationTypeBaseChange.specMap_comp', hbase]

  let x' : PolarisedAbelianScheme.typeGroup δ →
      SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₁)))) u'.f := fun hh =>
    ⟨hg.lift (Spec.map (CommRingCat.ofHom ι) ≫ (x hh).1) (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₁))))
      (by rw [Category.assoc, (x hh).2, hbase']), hg.lift_snd _ _ _⟩
  have hx'g : ∀ hh, (x' hh).1 ≫ gA = Spec.map (CommRingCat.ofHom ι) ≫ (x hh).1 := fun hh => hg.lift_fst _ _ _
  have hom : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' u'.f),
      (u'.L.mul t' P Q).1 ≫ gA =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1 := fun T t' P Q => hmul t' P Q
  refine ⟨S' ⊗[S] S₁, inferInstance, inferInstance, inferInstance, inferInstance, x', ⟨?_, ?_⟩, ?_, ?_⟩
  ·
    apply Subtype.ext
    apply hg.hom_ext
    · rw [hx'g, hx0, FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.one_val_comp u.L u'.L (Spec.map (CommRingCat.ofHom φ)) gA hg.w hom]
      have := congrArg Subtype.val (u.L.one_natural (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))
        (Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S₁))) (Spec.map (CommRingCat.ofHom ι)) rfl)
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this]
      exact FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_nsmul_pow_eq_one_of_isInfinitesimal_of_smooth.FormalGroupAlongUnit.one_val_congr u.L hbase'
    · rw [(x' 0).2, (u'.L.one _).2]
  ·
    intro hh hh'
    apply Subtype.ext
    apply hg.hom_ext
    · rw [hx'g, hxadd, hom]
      have := congrArg Subtype.val (u.L.mul_natural (Spec.map (CommRingCat.ofHom (algebraMap S S₁)))
        (Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S₁))) (Spec.map (CommRingCat.ofHom ι)) rfl
        (x hh) (x hh'))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at this
      rw [this]
      exact FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_isPullback_of_isPullback_of_iso.PolarisedIsoOfPullback.mul_val_congr u.L hbase' _ _ _ _
        (by rw [GoodReductionJacobian.schemeHomOverComp_coe]; exact (hx'g hh).symm)
        (by rw [GoodReductionJacobian.schemeHomOverComp_coe]; exact (hx'g hh').symm)
    · rw [(x' _).2, (u'.L.mul _ _ _).2]
  ·
    intro k _ _ sk hh hh' heq
    apply hdist k (sk.comp ι) hh hh'
    have := congrArg (· ≫ gA) heq
    simp only [Category.assoc, hx'g] at this
    rw [← PolarisationTypeBaseChange.specMap_comp', Category.assoc, Category.assoc]
    exact this
  ·
    intro R _ _ y
    let algS₁R : Algebra S₁ R := ((algebraMap (S' ⊗[S] S₁) R).comp ι).toAlgebra
    have hMK := AlgebraicGeometry.Polarisation.memKernel_iff_memKernel_comp_of_isPullback φ hg u.L u'.L
      (fun t' P Q => hmul t' P Q) u.pol u.pol_isInvertible u'.pol epol _ y
    have ht : Spec.map (CommRingCat.ofHom ((algebraMap (S' ⊗[S] S₁) R).comp (algebraMap S' (S' ⊗[S] S₁)))) ≫
        Spec.map (CommRingCat.ofHom φ) =
        Spec.map (CommRingCat.ofHom ((algebraMap S₁ R).comp (algebraMap S S₁))) := by
      rw [PolarisationTypeBaseChange.specMap_comp']
      congr 2
      change ((algebraMap (S' ⊗[S] S₁) R).comp (algebraMap S' (S' ⊗[S] S₁))).comp φ =
        ((algebraMap (S' ⊗[S] S₁) R).comp ι).comp (algebraMap S S₁)
      rw [RingHom.comp_assoc, RingHom.comp_assoc, hbase]
    rw [hMK, PolarisationTypeBaseChange.memKernel_congr u.L u.pol ht _ ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2, ht]⟩ rfl,
      hK R ⟨y.1 ≫ gA, _⟩]
    refine exists_congr fun m => exists_congr fun r => and_congr_right fun _ => forall_congr' fun j =>
      exists_congr fun hh => ?_
    constructor
    · intro H
      apply hg.hom_ext
      · rw [Category.assoc, H, Category.assoc, hx'g, ← Category.assoc, PolarisationTypeBaseChange.specMap_comp']
      · rw [Category.assoc, y.2, Category.assoc, (x' hh).2, PolarisationTypeBaseChange.specMap_comp', PolarisationTypeBaseChange.specMap_comp']
    · intro H
      have := congrArg (· ≫ gA) H
      simp only [Category.assoc, hx'g] at this
      rw [this, ← Category.assoc, PolarisationTypeBaseChange.specMap_comp']
end S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_hasPrincipalRoot_of_isPullback


attribute [local instance] MvPolynomial.gradedAlgebra

open scoped TensorProduct BigOperators
p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u v

noncomputable section

namespace MumfordBundleBaseChange

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}

variable {S' : Type u} [CommRing S'] {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of S')}

attribute [local simp] FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.pushAlong_val

section Hom

variable (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
  (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
  (hom : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ u =
      (L.mul (t' ≫ ψ)
        ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, Q.2]⟩).1)

open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (pushAlong)
include hom in

theorem locIso_sliceAt_iff (hP : IsPullback u f' f ψ) (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛)
    {R : Type u} [CommRing R] (t' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S')) (x' : SchemeHomOver t' f') :
    LocIsoOnBase (pullback.snd f' t')
        ((Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)))
        (𝟙_ ((pullback f' t').Modules)) ↔
      LocIsoOnBase (pullback.snd f (t' ≫ ψ))
        ((Scheme.Modules.pullback (sliceAt f (pushAlong ψ u hu t' x'))).obj (mumfordBundle f L 𝓛))
        (𝟙_ ((pullback f (t' ≫ ψ)).Modules)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Polarisation_memKernel_iff_memKernel_comp_of_isPullback.MumfordBundleBaseChange.locIso_sliceAt_iff L L' ψ u hu hom hP 𝓛 hinv t' x'

open FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux (one_val_comp)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback.MumfordBundleBaseChange (pushAlong_one)
end Hom

end MumfordBundleBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_hasPrincipalRoot_of_isPullback.MumfordBundleBaseChange"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_hasPrincipalRoot_of_isPullback.MumfordBundleBaseChange"

namespace PrincipalRootBaseChange

noncomputable def tensorPowPullbackIso {Y Y' : Scheme.{0}} (p : Y' ⟶ Y) (M : Y.Modules) :
    ∀ n : ℕ, (Scheme.Modules.pullback p).obj (Scheme.Modules.moduleTensorPower M n) ≅ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback p).obj M) n
  | 0 => Scheme.Modules.pullbackTensorUnitObjIso p
  | n + 1 => Scheme.Modules.pullbackTensorObjIso p _ _ ≪≫ (tensorPowPullbackIso p M n ⊗ᵢ Iso.refl _)

end PrincipalRootBaseChange
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_hasPrincipalRoot_of_isPullback.MumfordBundleBaseChange"

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isSymmetric_of_isPullback (MumfordBundleBaseChange.negMor_comp)
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.hasPrincipalRoot_of_isPullback
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u u') (hu : PolarisedAbelianScheme.HasPrincipalRoot u) :
    PolarisedAbelianScheme.HasPrincipalRoot u' := by
  classical
  obtain ⟨gA, hg, hmul, -, ⟨epol⟩⟩ := h
  obtain ⟨S₂, _, _, hff, hS₂⟩ := hu
  let algS' : Algebra S S' := φ.toAlgebra
  have := hff

  let L₂ := u.L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap S S₂)))
  have hL₂ : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of S₂))
      (P Q : SchemeHomOver t' (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))))),
      (L₂.mul t' P Q).1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))) =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S S₂)))
          ⟨P.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))),
            by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))),
            by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1 :=
    fun T t' P Q => pullback.lift_fst _ _ _
  obtain ⟨𝓛₀, a, b, hab, hinv, hker, hloc⟩ := hS₂ L₂ hL₂

  let ι : S₂ →+* S' ⊗[S] S₂ := (Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S₂)).toRingHom
  have hbase : (algebraMap S' (S' ⊗[S] S₂)).comp φ = ι.comp (algebraMap S S₂) := by
    ext s
    change algebraMap S' (S' ⊗[S] S₂) (algebraMap S S' s) =
      Algebra.TensorProduct.includeRight (R := S) (A := S') (B := S₂) (algebraMap S S₂ s)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hbase' : Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S₂)) =
      Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂))) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback.PolarisationTypeBaseChange.specMap_comp', FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isOfType_of_isPullback.PolarisationTypeBaseChange.specMap_comp', hbase]
  refine ⟨S' ⊗[S] S₂, inferInstance, inferInstance, inferInstance, ?_⟩
  intro L'' hL''

  let ρ : pullback u'.f (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂)))) ⟶
      pullback u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))) :=
    pullback.lift (pullback.fst _ _ ≫ gA) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ι))
      (by rw [Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hbase'])
  have hρ1 : ρ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ gA := pullback.lift_fst _ _ _
  have hρ2 : ρ ≫ pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))) =
      pullback.snd u'.f (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂)))) ≫ Spec.map (CommRingCat.ofHom ι) :=
    pullback.lift_snd _ _ _
  have hP : IsPullback ρ (pullback.snd u'.f (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂)))))
      (pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂)))) (Spec.map (CommRingCat.ofHom ι)) :=
    FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_rosatiCompatible_of_rosatiCompatible_generic_of_isDiscreteValuationRing.CanonicalPolarisationBaseChange.isPullback_of_lift hg _ _ _ hbase'.symm ρ hρ1 hρ2
  have hom : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S₂)))
      (P Q : SchemeHomOver t' (pullback.snd u'.f (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂)))))),
      (L''.mul t' P Q).1 ≫ ρ =
        (L₂.mul (t' ≫ Spec.map (CommRingCat.ofHom ι))
          ⟨P.1 ≫ ρ, by rw [Category.assoc, hρ2, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ ρ, by rw [Category.assoc, hρ2, ← Category.assoc, Q.2]⟩).1 := by
    intro T t' P Q
    apply pullback.hom_ext
    · rw [Category.assoc, hρ1, ← Category.assoc, hL'' T t' P Q, hmul, hL₂]
      exact FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_isPullback_of_isPullback_of_iso.PolarisedIsoOfPullback.mul_val_congr u.L (by rw [Category.assoc, Category.assoc, hbase']) _ _ _ _
        (by simp only [Category.assoc, hρ1]) (by simp only [Category.assoc, hρ1])
    · have l : ((L''.mul t' P Q).1 ≫ ρ) ≫ pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))) =
          t' ≫ Spec.map (CommRingCat.ofHom ι) := by
        rw [Category.assoc, hρ2, ← Category.assoc, (L''.mul t' P Q).2]
      rw [l, (L₂.mul _ _ _).2]

  refine ⟨(Scheme.Modules.pullback ρ).obj 𝓛₀, a, b, hab, hinv.pullback ρ,
    FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.kernelTrivial_of_isPullback L₂ L'' (Spec.map (CommRingCat.ofHom ι)) ρ hρ2 hom hP 𝓛₀ hinv hker, ?_⟩
  have H := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
    (g := pullback.snd u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))))
    (pullback.snd u'.f (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂))))) ρ (Spec.map (CommRingCat.ofHom ι)) hρ2 hloc
  have I1 : (Scheme.Modules.pullback ρ).obj
      ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S S₂))))).obj u.pol) ≅
      (Scheme.Modules.pullback (pullback.fst u'.f (Spec.map (CommRingCat.ofHom (algebraMap S' (S' ⊗[S] S₂)))))).obj u'.pol :=
    (Scheme.Modules.pullbackComp ρ _).app u.pol ≪≫ (Scheme.Modules.pullbackCongr hρ1).app u.pol ≪≫
      ((Scheme.Modules.pullbackComp _ gA).app u.pol).symm ≪≫ (Scheme.Modules.pullback _).mapIso epol
  have hneg := MumfordBundleBaseChange.negMor_comp L₂ L'' (Spec.map (CommRingCat.ofHom ι)) ρ hρ2 hom
  have Ineg : (Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback (negMor _ L₂)).obj 𝓛₀) ≅
      (Scheme.Modules.pullback (negMor _ L'')).obj ((Scheme.Modules.pullback ρ).obj 𝓛₀) :=
    (Scheme.Modules.pullbackComp ρ (negMor _ L₂)).app 𝓛₀ ≪≫ (Scheme.Modules.pullbackCongr hneg.symm).app 𝓛₀ ≪≫
      ((Scheme.Modules.pullbackComp (negMor _ L'') ρ).app 𝓛₀).symm
  have I2 : (Scheme.Modules.pullback ρ).obj
      (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor _ L₂)).obj 𝓛₀) b) ≅
      Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback ρ).obj 𝓛₀) a ⊗
        Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor _ L'')).obj ((Scheme.Modules.pullback ρ).obj 𝓛₀)) b :=
    Scheme.Modules.pullbackTensorObjIso ρ _ _ ≪≫
      (PrincipalRootBaseChange.tensorPowPullbackIso ρ 𝓛₀ a ⊗ᵢ (PrincipalRootBaseChange.tensorPowPullbackIso ρ _ b ≪≫ FermatProofs.RiemannThetaCommutatorLevelPairing.CommutatorLevelPairing.tensorPowCongrOfIso Ineg b))
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.locIsoOnBase_of_iso _ I1.symm)
    ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans H (FermatProofs.S_AlgebraicGeometry_Polarisation_kernelTrivial_pullback_fst_of_kernelTrivial.AlgebraicGeometry.Polarisation.KernelBaseChangeAux.locIsoOnBase_of_iso _ I2))
end S_AlgebraicGeometry_PolarisedAbelianScheme_hasPrincipalRoot_of_isPullback
end FermatProofs

namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_rootedSymmetricOfType_of_isPullback


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.rootedSymmetricOfType_of_isPullback
    {g d n : ℕ} (δ : Fin g → ℕ)
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (h : PolarisedAbelianScheme.IsPullback φ u u') (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) :
    PolarisedAbelianScheme.RootedSymmetricOfType δ S' u' :=
  ⟨AlgebraicGeometry.PolarisedAbelianScheme.isSymmetric_of_isPullback φ u u' h hu.1,
    AlgebraicGeometry.PolarisedAbelianScheme.isOfType_of_isPullback δ φ u u' h hu.2.1,
    AlgebraicGeometry.PolarisedAbelianScheme.hasPrincipalRoot_of_isPullback φ u u' h hu.2.2⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_rootedSymmetricOfType_of_isPullback
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_rootedSymmetricOfType


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_rootedSymmetricOfType
    {g N n : ℕ} (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1) (hn : 3 ≤ n)
    {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S)) (hd : IsUnit ((N + 1 : ℕ) : S))
    (u : PolarisedAbelianScheme g (N + 1) n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) :
    PolarisedAbelianScheme.ThetaTypeLocally δ S u := by
  classical
  intro R _ _ ζ hζ hζu
  have hcard : Fintype.card (Fin (N + 1)) = Fintype.card ((i : Fin g) → ZMod (δ i)) := by
    rw [Fintype.card_fin, Fintype.card_pi]; simp only [ZMod.card]; exact hδd.symm
  let e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)) := Fintype.equivOfCardEq hcard
  obtain ⟨uR, huR⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback_univ (algebraMap S R) u
  have hrs : PolarisedAbelianScheme.RootedSymmetricOfType δ R uR :=
    AlgebraicGeometry.PolarisedAbelianScheme.rootedSymmetricOfType_of_isPullback δ (algebraMap S R) u uR huR hu
  have hdR : IsUnit ((N + 1 : ℕ) : R) := by simpa only [map_natCast] using hd.map (algebraMap S R)
  obtain ⟨R', instR', instAlg, hff, het, ⟨F⟩⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_schrodingerFrame_of_rootedSymmetricOfType δ hδd hdR uR hrs
  obtain ⟨X', hpb, had⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isPullback_isThetaAdapted_of_schrodingerFrame δ e R' uR F
  exact ⟨R', instR', instAlg, hff, het, X', e,
    AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S R) (algebraMap R R') u uR
      X'.toPolarisedAbelianScheme huR hpb, had⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_rootedSymmetricOfType
end FermatProofs
