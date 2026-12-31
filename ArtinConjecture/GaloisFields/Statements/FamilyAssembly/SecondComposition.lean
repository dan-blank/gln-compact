import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Statement
import ArtinConjecture.GaloisFields.Families.CyclicDescent.ApproximantsStatement
import ArtinConjecture.GaloisFields.Families.CyclicDescent.TraceFormulaStatement
import ArtinConjecture.GaloisFields.Families.CyclicDescent.RationalEulerStatement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilySecondComposition
open ArtinGalois.Fam

def FixedComponentBaseChangeImplication : Prop := ∀ [CanP], FixedComponentDescentParts.Hyp → FixedComponentDescentBaseChange

def SecondConclusionWithTraces : Prop := ∀ [CanP], Up → CanHypTr → AutomorphicInputs → ComplexFreeFamilyTheorems → AnchorRecognitionFamilyTheorems → BaseChangeDescentFamilyTheorems ∧ FixedComponentDescentBaseChange

end ArtinGalois.Fam.FamilySecondComposition
