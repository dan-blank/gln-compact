import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.NumberFields.LargeField.Monotone

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc IntermediateField

namespace ArtinGaloisProofs.B3setup
open ArtinGaloisProofs.EvenDegree (gmem mem_gal_sup_iff_and mem_gal_of_le_of_mem_gal)

def Stable (H : Subgroup AbsGaloisRat) (A : Fld) : Prop := ∀ g ∈ H, ∀ x ∈ A, g x ∈ A

theorem galOver_of {F W : Fld} (h : F ≤ W) (hs : Stable (Gal F) W) : CharactersWithLocalConditions.GalOver F W := by
  refine ⟨h, fun g hg k hk => gmem.2 fun x hx => ?_⟩
  show g (k (g⁻¹ x)) = x
  rw [gmem.1 hk _ (hs _ (inv_mem hg) x hx)]
  exact g.apply_symm_apply x

end ArtinGaloisProofs.B3setup
