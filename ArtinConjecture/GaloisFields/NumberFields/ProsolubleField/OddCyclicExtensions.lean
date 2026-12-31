import ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem mem_gal_galoisClosure {F E : Fld} {k : AbsGaloisRat} (h : ∀ g ∈ Gal F, g⁻¹ * k * g ∈ Gal E) : k ∈ Gal (RelativeGaloisClosure F E) := by
  have : RelativeGaloisClosure F E ≤ IntermediateField.fixedField (Subgroup.zpowers k) := by
    refine iSup_le fun g => ?_
    rw [fix_iff]
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (mem_Gal.mp (h g g.2)) y hy
    have h2 : (g : AbsGaloisRat) ((((g : AbsGaloisRat))⁻¹ * k * (g : AbsGaloisRat)) y) = k ((g : AbsGaloisRat) y) := by simp [AlgEquiv.mul_apply]
    rw [h1] at h2
    exact h2.symm
  rw [fix_iff] at this
  exact mem_Gal.mpr this

theorem Gal_conj' {F W : Fld} (hS : Stab F W) {g k : AbsGaloisRat} (hg : g ∈ Gal F) (hk : k ∈ Gal W) : g⁻¹ * k * g ∈ Gal W := by
  have := Gal_conj hS (inv_mem hg) hk
  simpa using this

end ArtinGaloisProofs.b1_omega
