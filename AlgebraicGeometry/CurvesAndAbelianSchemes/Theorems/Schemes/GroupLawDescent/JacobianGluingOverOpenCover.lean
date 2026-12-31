import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_forall_mul_eq_of_iSup_eq_top

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GroupLawGluing

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))

section Lift

theorem range_subset {W : (Spec (CommRingCat.of R)).Opens} {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {a : T ⟶ A} (ha : a ≫ f = t) (hW : ∀ p : ↥T, t.base p ∈ W) :
    Set.range a.base ⊆ Set.range (f ⁻¹ᵁ W).ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨p, rfl⟩
  show f.base (a.base p) ∈ W
  rw [← Scheme.Hom.comp_apply, ha]
  exact hW p

noncomputable def liftW (W : (Spec (CommRingCat.of R)).Opens) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a : T ⟶ A) (ha : a ≫ f = t) (hW : ∀ p : ↥T, t.base p ∈ W) : T ⟶ (f ⁻¹ᵁ W : Scheme.{u}) :=
  IsOpenImmersion.lift (f ⁻¹ᵁ W).ι a (range_subset f ha hW)

@[scoped simp]
theorem liftW_ι (W : (Spec (CommRingCat.of R)).Opens) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a : T ⟶ A) (ha : a ≫ f = t) (hW : ∀ p : ↥T, t.base p ∈ W) :
    liftW f W t a ha hW ≫ (f ⁻¹ᵁ W).ι = a :=
  IsOpenImmersion.lift_fac _ _ _

noncomputable def liftPt (W : (Spec (CommRingCat.of R)).Opens) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a : T ⟶ A) (ha : a ≫ f = t) (hW : ∀ p : ↥T, t.base p ∈ W) : SchemeHomOver t ((f ⁻¹ᵁ W).ι ≫ f) :=
  ⟨liftW f W t a ha hW, by rw [← Category.assoc, liftW_ι, ha]⟩

@[scoped simp]
theorem liftPt_coe (W : (Spec (CommRingCat.of R)).Opens) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a : T ⟶ A) (ha : a ≫ f = t) (hW : ∀ p : ↥T, t.base p ∈ W) :
    (liftPt f W t a ha hW).1 = liftW f W t a ha hW := rfl

end Lift

end GroupLawGluing
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_forall_mul_eq_of_iSup_eq_top.GroupLawGluing"

end S_GoodReductionJacobian_RelativeGroupLaw_exists_forall_mul_eq_of_iSup_eq_top
end FermatProofs
end
