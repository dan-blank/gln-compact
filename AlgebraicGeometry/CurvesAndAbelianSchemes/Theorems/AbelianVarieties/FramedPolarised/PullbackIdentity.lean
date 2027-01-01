import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.RestrictScalars
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.DeterminedBySectionsUniverse
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_id


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

universe u

namespace FramedPullbackIdentity

theorem mul_val_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (h : t₁ = t₂)
    (x₁ y₁ : SchemeHomOver t₁ f) (x₂ y₂ : SchemeHomOver t₂ f) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    (L.mul t₁ x₁ y₁).1 = (L.mul t₂ x₂ y₂).1 := by
  subst h
  obtain rfl : x₁ = x₂ := Subtype.ext hx
  obtain rfl : y₁ = y₂ := Subtype.ext hy
  rfl

theorem toProj_eq_of_sigma_eq {S : Type u} [CommRing S] {A : Scheme.{u}} {f g : A ⟶ Spec (CommRingCat.of S)} (hfg : g = f)
    {L : A.Modules} {N : ℕ} (P1 : Scheme.Modules.ProjPresentation L g N) (P2 : Scheme.Modules.ProjPresentation L f N)
    (h : ∀ i, P1.σ i = P2.σ i) : P1.toProj = P2.toProj := by
  subst hfg
  exact AlgebraicGeometry.Scheme.Modules.ProjPresentation.toProj_eq_of_forall_sections_eq_univ P1 P2 h

theorem main
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) :
    FramedPolarisedAbelianScheme.IsPullback (RingHom.id S) X X := by
  let : Algebra S S := (RingHom.id S).toAlgebra
  have hS : Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _ := by rw [CommRingCat.ofHom_id, Spec.map_id]
  have hg : IsPullback (𝟙 X.A) X.f X.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
    rw [hS]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  refine ⟨𝟙 X.A, hg, ?_, ?_, ⟨(Scheme.Modules.pullbackId X.A).app X.pol⟩, ?_⟩
  · intro T t' x y
    rw [Category.comp_id]
    exact mul_val_congr X.L (by rw [hS, Category.comp_id]) x y _ _ (by simp) (by simp)
  · intro i
    rw [hS, Category.comp_id, Category.id_comp]
  ·
    obtain ⟨P1, hσ, hπ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_sigma_eq_toProj_eq_comp_map_of_algebraMap
      (R := S) (A := S) X.frame
    have hbase : X.f = X.f ≫ Spec.map (CommRingCat.ofHom (algebraMap S S)) := by
      rw [RingHom.algebraMap_toAlgebra, hS, Category.comp_id]
    have e := toProj_eq_of_sigma_eq hbase.symm P1 X.frame hσ
    rw [Category.id_comp, ← hπ, e]

end FramedPullbackIdentity

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) :
    FramedPolarisedAbelianScheme.IsPullback (RingHom.id S) X X :=
  FramedPullbackIdentity.main X
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_id
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_id
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S) :
    FramedPolarisedAbelianScheme.IsPullback (RingHom.id S) X X := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isPullback_id.solution
end
