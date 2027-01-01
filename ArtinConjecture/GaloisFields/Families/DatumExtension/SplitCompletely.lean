import ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
import ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PlacesOverExtension
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam (PlaceLiesAbove Lies EOv)
open LocalCorrespondence (lf)

section
variable {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A')

theorem placeOver_iff (w : RamanujanSelberg.Pl A') (v : RamanujanSelberg.Pl A) : letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PlaceLiesAbove w v ↔ w.asIdeal.under (𝓞 A) = v.asIdeal := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  constructor
  · rintro ⟨P, _, hw, hv⟩
    rw [← hw, Ideal.under_under, hv]
  · intro e
    obtain ⟨P, hP, hP'⟩ := ArtinGaloisProofs.F13_zero.lies_ex w
    exact ⟨P, hP, hP', by rw [← Ideal.under_under (B := 𝓞 A') P, hP', e]⟩

theorem ramificationIdx_inertiaDeg_eq_one {v : RamanujanSelberg.Pl A} (hD : ∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal A ≤ Gal A') {w : RamanujanSelberg.Pl A'} (hw : PlaceLiesAbove w v) :
    letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
    w.asIdeal.ramificationIdx (𝓞 A) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 A) = 1 := by
  letI : Algebra A A' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A A' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨P, hP, hw', hv'⟩ := hw
  have hd := (CharactersWithLocalConditions.dict A A' P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD P ⟨hP, hv'⟩)
  rw [hw'] at hd
  exact hd

end
end ArtinGaloisProofs.PlacesOverExtension
