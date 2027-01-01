import Mathlib
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.EvenDegree
open ArtinGalois.Data DworkFamily.St

theorem gmem {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem mem_gal_sup_iff_and {k k' : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ k') ↔ g ∈ Gal k ∧ g ∈ Gal k' := by
  simp [Gal, IntermediateField.fixingSubgroup_sup]

theorem mem_gal_of_le_of_mem_gal {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  gmem.mpr fun x hx => gmem.mp hg x (h hx)

end ArtinGaloisProofs.EvenDegree
