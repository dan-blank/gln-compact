import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianPointedMorphismIsHomomorphism
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isCommutative


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NeronModelInfra (SchemeHomOver)

universe u

namespace AbelianSchemeCommutative

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem inv_natural (L : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  let := L.pointGroup t'
  have h : L.mul t' (schemeHomOverComp ψ hψ (L.inv t x)) (schemeHomOverComp ψ hψ x) = L.one t' := by
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, L.one_natural]
  exact eq_inv_of_mul_eq_one_left h

noncomputable def invHom (L : RelativeGroupLaw R f) : SchemeHomOver f f :=
  L.inv f (NeronModelInfra.schemeHomOverId f)

theorem schemeHomOverComp_invHom (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (invHom L) = L.inv t x := by
  have hx : schemeHomOverComp x.1 x.2 (NeronModelInfra.schemeHomOverId f) = x :=
    Subtype.ext (Category.comp_id _)
  have h := inv_natural L f t x.1 x.2 (NeronModelInfra.schemeHomOverId f)
  rw [hx] at h
  rw [← h]
  rfl

end AbelianSchemeCommutative

open AbelianSchemeCommutative in
theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f) : L.IsCommutative := by

  have hφ : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of R)))) (invHom L) =
      L.one (𝟙 (Spec (CommRingCat.of R))) := by
    let := L.pointGroup (𝟙 (Spec (CommRingCat.of R)))
    rw [schemeHomOverComp_invHom]
    exact inv_one
  intro T t x y
  let := L.pointGroup t
  have hinv : ∀ a b : SchemeHomOver t f, (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
    intro a b
    have hab := AbelianSchemePropertyBundle.schemeHomOverComp_mul_eq_mul_of_schemeHomOverComp_one_eq_one
      hA hA L L (invHom L) hφ t a b
    rw [schemeHomOverComp_invHom, schemeHomOverComp_invHom, schemeHomOverComp_invHom] at hab
    exact hab
  have hxy := hinv x⁻¹ y⁻¹
  rw [mul_inv_rev, inv_inv, inv_inv] at hxy
  exact hxy.symm
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_isCommutative
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.isCommutative
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (hA : AbelianSchemePropertyBundle R f) (L : RelativeGroupLaw R f) : L.IsCommutative := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_isCommutative.solution
end
