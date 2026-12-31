import ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.top_w
open DworkFamily.St

theorem finGal_closure (K : Fld) [NumberField K] :
    ArtinGalois.Data.FinGal (IntermediateField.normalClosure ℚ K Qb) := by
  haveI : FiniteDimensional ℚ K := inferInstance
  haveI : Normal ℚ (IntermediateField.normalClosure ℚ K Qb) := normalClosure.normal ℚ K Qb
  exact ⟨inferInstance, ⟨⟩⟩

end ArtinGaloisProofs.top_w
