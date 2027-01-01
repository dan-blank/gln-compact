import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import ArtinConjecture.GaloisFields.Families.DatumExistence.ConclusionStatement
import ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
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
