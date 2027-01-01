import ArtinConjecture.GaloisFields.Families.DatumExtension.SplitCompletely
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.PlacesOverExtension
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Fam (PlaceLiesAbove Lies Base)

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem gal_anti {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  mem_gal.2 fun x hx => mem_gal.1 hg x (h hx)

theorem gal_sup {k k' : Fld} {g : AbsGaloisRat} (h1 : g ∈ Gal k) (h2 : g ∈ Gal k') : g ∈ Gal (k ⊔ k') := by
  show g ∈ (k ⊔ k').fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨h1, h2⟩

end ArtinGaloisProofs.PlacesOverExtension
