import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.LevelGroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.EndomorphismIsScalar
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FaithfulScalarAction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfPullback
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one.AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace Opposite AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one.AlgebraicGeometry.Polarisation"

open scoped BigOperators

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_preimage Scheme.Modules.pullback Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme Scheme.Modules.Hom.id_app Spec.preimage Scheme.Modules Scheme.ΓSpecIso Polarisation.ThetaPt PolarisedAbelianScheme Scheme.Modules.IsInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app empty Modules.Hom Modules.Hom.id_app Hom.comp_app Modules Opens ΓSpecIso"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pullback Hom.comp_app pushforwardId pushforwardId_inv_app_app Hom pushforward_map_app Hom.id_app pullbackPushforwardAdjunction pullbackId conjugateEquiv_pullbackId_hom topRes topRes_top IsInvertible.pullback pullbackLocalSection pullbackLocalSection_def IsInvertible.exists_forall_app_eq_smul IsInvertible.eq_one_of_forall_smul_eq"
namespace C8a
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem comp_app_apply {X : Scheme.{0}} {M N K : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ K) (U : X.Opens)
    (x : Γ(M, U)) : (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := rfl

theorem pullbackId_hom_app_app_pullbackLocalSection {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ((pullbackId X).hom.app M).app ((𝟙 X) ⁻¹ᵁ U) (pullbackLocalSection (𝟙 X) s) = s := by
  have h := unit_conjugateEquiv (CategoryTheory.Adjunction.id (C := X.Modules)) (pullbackPushforwardAdjunction (𝟙 X))
    (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom] at h
  have h2 : (CategoryTheory.Adjunction.id.unit.app M ≫ (pushforwardId X).inv.app ((𝟭 X.Modules).obj M)).app U s =
      ((pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫ (pushforward (𝟙 X)).map ((pullbackId X).hom.app M)).app U s := by
    rw [h]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app] at h2
  change ((pushforwardId X).inv.app ((𝟭 X.Modules).obj M)).app U ((CategoryTheory.Adjunction.id.unit.app M).app U s) =
    ((pushforward (𝟙 X)).map ((pullbackId X).hom.app M)).app U
      (((pullbackPushforwardAdjunction (𝟙 X)).unit.app M).app U s) at h2
  rw [pushforward_map_app, pushforwardId_inv_app_app, ← pullbackLocalSection_def] at h2
  exact h2.symm

theorem pullbackLocalSection_id_top_eq {X : Scheme.{0}} (M : X.Modules) (s : Γ(M, ⊤)) :
    (pullbackLocalSection (𝟙 X) s : Γ((Scheme.Modules.pullback (𝟙 X)).obj M, ⊤)) =
      ((pullbackId X).inv.app M).app ⊤ s := by
  have hiso : ((pullbackId X).hom.app M).app ⊤ ≫ ((pullbackId X).inv.app M).app ⊤ = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
  have h2 : ((pullbackId X).inv.app M).app ⊤ (((pullbackId X).hom.app M).app ⊤
      (pullbackLocalSection (𝟙 X) s : Γ((Scheme.Modules.pullback (𝟙 X)).obj M, ⊤))) =
      (pullbackLocalSection (𝟙 X) s : Γ((Scheme.Modules.pullback (𝟙 X)).obj M, ⊤)) :=
    ConcreteCategory.congr_hom hiso _
  have h3 : ((pullbackId X).hom.app M).app ⊤
      (pullbackLocalSection (𝟙 X) s : Γ((Scheme.Modules.pullback (𝟙 X)).obj M, ⊤)) = s :=
    pullbackId_hom_app_app_pullbackLocalSection M ⊤ s
  rw [h3] at h2
  exact h2.symm

def actOf {X : Scheme.{0}} (M : X.Modules) (a : X ⟶ X) (φ : (Scheme.Modules.pullback a).obj M ≅ M) (s : Γ(M, ⊤)) :
    Γ(M, ⊤) :=
  (φ.hom.app (a ⁻¹ᵁ ⊤) (pullbackLocalSection a s) : Γ(M, a ⁻¹ᵁ ⊤))

theorem actOf_eq {X : Scheme.{0}} (M : X.Modules) (a : X ⟶ X) (φ : (Scheme.Modules.pullback a).obj M ≅ M) (s : Γ(M, ⊤)) :
    actOf M a φ s = φ.hom.app ⊤ (pullbackLocalSection a s : Γ((Scheme.Modules.pullback a).obj M, ⊤)) := rfl

theorem exists_units_forall_actOf_eq_smul {X : Scheme.{0}} (M : X.Modules) (hM : Scheme.Modules.IsInvertible M)
    {a : X ⟶ X} (ha : a = 𝟙 X) (φ : (Scheme.Modules.pullback a).obj M ≅ M) :
    ∃ v : Γ(X, ⊤)ˣ, ∀ s : Γ(M, ⊤), actOf M a φ s = (v : Γ(X, ⊤)) • s := by
  subst ha

  let γ : M ≅ M := ((pullbackId X).app M).symm ≪≫ φ
  obtain ⟨w, hw⟩ := hM.exists_forall_app_eq_smul γ.hom
  obtain ⟨w', hw'⟩ := hM.exists_forall_app_eq_smul γ.inv
  have h1 : w' * w = 1 := by
    apply hM.eq_one_of_forall_smul_eq
    intro U s
    rw [map_mul, mul_smul, ← hw U s, ← hw' U (γ.hom.app U s), ← comp_app_apply, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app]
    rfl
  refine ⟨⟨w, w', by rw [mul_comm]; exact h1, h1⟩, fun s => ?_⟩
  rw [actOf_eq, pullbackLocalSection_id_top_eq]
  have h2 : φ.hom.app ⊤ (((pullbackId X).inv.app M).app ⊤ s) = γ.hom.app ⊤ s := by
    rw [← comp_app_apply]
    rfl
  rw [h2, hw ⊤ s]
  change topRes w ⊤ • s = _
  rw [topRes_top]

end AlgebraicGeometry.Scheme.Modules.C8a

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_preimage Scheme.Modules.pullback Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme Scheme.Modules.Hom.id_app Spec.preimage Scheme.Modules Scheme.ΓSpecIso"
namespace PolarisedAbelianScheme
p2m_export "AlgebraicGeometry.PolarisedAbelianScheme" "Iso IsPullback pol_isInvertible bundle L A f pol"
namespace C8a
p2m_open "AlgebraicGeometry.PolarisedAbelianScheme AlgebraicGeometry"

theorem exists_units_baseScalar_eq {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (v : Γ(pullback u.f t, ⊤)ˣ) :
    ∃ c : Rˣ, baseScalar u.f t (c : R) = (v : Γ(pullback u.f t, ⊤)) := by
  have hP : CategoryTheory.IsPullback (pullback.fst u.f t) (pullback.snd u.f t) u.f
      (Spec.map (CommRingCat.ofHom (Spec.preimage t).hom)) := by
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    exact CategoryTheory.IsPullback.of_hasPullback u.f t
  have bij := u.bundle.bijective_specIso_inv_comp_appTop_of_isPullback (Spec.preimage t).hom
    (pullback.snd u.f t) (pullback.fst u.f t) hP
  set E := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (pullback.snd u.f t).appTop).hom with hE
  have hbase : ∀ r : R, baseScalar u.f t r = E r := fun r => rfl
  obtain ⟨c, hc⟩ := bij.2 (v : Γ(pullback u.f t, ⊤))
  obtain ⟨c', hc'⟩ := bij.2 ((v⁻¹ : Γ(pullback u.f t, ⊤)ˣ) : Γ(pullback u.f t, ⊤))
  have hcc' : c * c' = 1 := bij.1 (by rw [map_mul, map_one, hc, hc', Units.mul_inv])
  have hc'c : c' * c = 1 := by rw [mul_comm]; exact hcc'
  exact ⟨⟨c, c', hcc', hc'c⟩, by rw [hbase]; exact hc⟩

end AlgebraicGeometry.PolarisedAbelianScheme.C8a

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_preimage Scheme.Modules.pullback Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme Scheme.Modules.Hom.id_app Spec.preimage Scheme.Modules Scheme.ΓSpecIso"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "translate_one translate ThetaPt.act baseScalar"
namespace ThetaPt
p2m_export "AlgebraicGeometry.Polarisation.ThetaPt" "one inv pt iso"
p2m_open "AlgebraicGeometry.Polarisation.ThetaPt AlgebraicGeometry.Polarisation AlgebraicGeometry"

theorem act_eq_actOf_translate {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {L : RelativeGroupLaw S f}
    {𝓛 : A.Modules} {R : Type} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)}
    (θ : ThetaPt f L 𝓛 t) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ.act s = Scheme.Modules.C8a.actOf _ (translate f L t θ.pt) θ.iso s := rfl

end AlgebraicGeometry.Polarisation.ThetaPt

theorem solution
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (θ : ThetaPt u.f u.L u.pol t) (hθ : θ.pt = u.L.one t) :
    ∃ c : Rˣ, ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤),
      θ.act s = baseScalar u.f t (c : R) • s := by
  obtain ⟨x, ψ⟩ := θ
  change x = u.L.one t at hθ
  subst hθ
  have hM : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) :=
    u.pol_isInvertible.pullback _
  obtain ⟨v, hv⟩ := Scheme.Modules.C8a.exists_units_forall_actOf_eq_smul _ hM (translate_one u.f u.L t) ψ
  obtain ⟨c, hc⟩ := PolarisedAbelianScheme.C8a.exists_units_baseScalar_eq u t v
  refine ⟨c, fun s => ?_⟩
  rw [ThetaPt.act_eq_actOf_translate, hc]
  exact hv s

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (θ : ThetaPt u.f u.L u.pol t) (hθ : θ.pt = u.L.one t) :
    ∃ c : Rˣ, ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤),
      θ.act s = baseScalar u.f t (c : R) • s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one.solution
end
