import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperIntegralConstants02
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.FaithfullyFlatDescent
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_appTop_fibre_of_isPullback


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {T : Type u} [CommRing T] {A₀ : Scheme.{u}} {f₀ : A₀ ⟶ Spec (CommRingCat.of T)}
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {k : Type u} [Field k] (ρ : T →+* k)
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of k)) (i₀ : Ak ⟶ A₀)
    (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ))) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fk.appTop).hom := by
  have hk : AbelianSchemePropertyBundle k fk := h₀.of_isPullback hi₀
  have : IsProper fk := hk.proper
  have : GeometricallyIntegral fk := hk.geometricallyIntegral
  have : CompactSpace ↥Ak := QuasiCompact.compactSpace_of_compactSpace fk
  have : QuasiSeparatedSpace ↥Ak := (quasiSeparated_iff_quasiSeparatedSpace fk).mp inferInstance
  apply AlgebraicGeometry.bijective_appTop_of_bijective_appTop_pullback_snd_of_faithfullyFlat fk (AlgebraicClosure k)
  have : IsIntegral (pullback fk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd fk _)
  exact AlgebraicGeometry.bijective_algebraMap_appTop_of_isProper_of_isIntegral (AlgebraicClosure k) (pullback.snd fk _)

end S_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_appTop_fibre_of_isPullback
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding bijective_algebraMap_appTop_of_isProper_of_isIntegral bijective_appTop_of_bijective_appTop_pullback_snd_of_faithfullyFlat

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_appTop_fibre_of_isPullback
    {T : Type u} [CommRing T] {A₀ : Scheme.{u}} {f₀ : A₀ ⟶ Spec (CommRingCat.of T)}
    (h₀ : AbelianSchemePropertyBundle T f₀)
    {k : Type u} [Field k] (ρ : T →+* k)
    {Ak : Scheme.{u}} (fk : Ak ⟶ Spec (CommRingCat.of k)) (i₀ : Ak ⟶ A₀)
    (hi₀ : IsPullback i₀ fk f₀ (Spec.map (CommRingCat.ofHom ρ))) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fk.appTop).hom := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_appTop_fibre_of_isPullback.solution
end
