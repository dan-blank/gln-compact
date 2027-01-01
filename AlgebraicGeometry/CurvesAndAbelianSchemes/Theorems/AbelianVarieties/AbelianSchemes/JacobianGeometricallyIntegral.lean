import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) : GeometricallyIntegral f := by
  rw [geometricallyIntegral_iff]
  intro K _ y Z fst snd hpb
  have hK : AbelianSchemePropertyBundle K (pullback.snd f y) :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.baseChange_of_field hA y
  have hgi : GeometricallyIntegral (pullback.snd f y) :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.geometricallyIntegral hK

  have : IsIntegral (Limits.pullback f y) := self_of_isIntegral_of_geometrically hgi.1

  exact IsIntegral.of_isIso hpb.isoPullback.inv
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing
end FermatProofs
section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.geometricallyIntegral_of_commRing
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) : GeometricallyIntegral f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing.solution
end
