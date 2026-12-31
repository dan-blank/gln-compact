import ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e52
open DworkFamily.St (Fld AbsGaloisRat Qb)
open ArtinGalois.Aut ArtinGalois.E ArtinGalois.BaseChangeIntermediate

theorem exists_galois (E : Fld) [NumberField E] :
    ∃ (L : Fld) (_ : NumberField L), E ≤ L ∧ ArtinGalois.Top.GalQ L := by
  haveI hn : Normal ℚ (IntermediateField.normalClosure ℚ E Qb) := normalClosure.normal ℚ E Qb
  refine ⟨IntermediateField.normalClosure ℚ E Qb,
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance },
    IntermediateField.le_normalClosure E, bot_le, fun g _ h hh => ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have hmem : g⁻¹ x ∈ IntermediateField.normalClosure ℚ E Qb :=
    IntermediateField.normal_iff_forall_map_le.1 hn (g⁻¹ : AbsGaloisRat).toAlgHom ⟨x, hx, rfl⟩
  have hfix : h (g⁻¹ x) = g⁻¹ x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ hmem
  show g (h (g⁻¹ x)) = x
  rw [hfix]
  exact g.apply_symm_apply x

end ArtinGaloisProofs.e_e52
