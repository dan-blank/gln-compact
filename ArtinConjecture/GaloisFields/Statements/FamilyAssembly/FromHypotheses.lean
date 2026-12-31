import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Conclusions
import ArtinConjecture.GaloisFields.Families.CyclicDescent.ApproximantsStatement
import ArtinConjecture.GaloisFields.Families.CyclicDescent.TraceFormulaStatement
import ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import ArtinConjecture.SolubleLayers.Main.Defs
set_option autoImplicit false
namespace ArtinGalois.Fam.FPart
open ArtinSoluble.Main
structure All : Prop where
  partF : FamilyTheorems
  out0 : ComplexFreeFamilyTheorems
  out1 : @AnchorRecognitionFamilyTheorems trueLoci
  out2 : @BaseChangeDescentFamilyTheorems trueLoci
  fixedComponentBaseChange : @FixedComponentDescentBaseChange trueLoci
  frob : @F8_cen.Frob trueLoci
def FamilyTheoremsOfFirstConclusion : Prop := FamilyAssemblyConclusions.FirstConclusionOfLocalGlobal → @Up trueLoci → @CanHypTr trueLoci → AutomorphicInputs → F8_cen.N_Units → F8B_hk2.CenParC → All
end ArtinGalois.Fam.FPart
