import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilyFirstComposition
open ArtinGalois.Fam

def PolarizationConclusion : Prop := ∀ [CanP], Up → AutomorphicInputs → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → ArtinGalois.Fam.F8_cen.Frob → FamilyPolarisationStatement
def AxisOpenLocusConclusion : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → InertPrimeNonzeroTrace → FamilyAxisTheorem → AxisOpenLocus

def GaloisSideFrobeniusConclusion : Prop := FamilyThroughAnchorImplication → ArtinGalois.Fam.F8_cen.N_Frob →
  ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems ∧ ArtinGalois.Fam.F8_cen.Frob
end ArtinGalois.Fam.FamilyFirstComposition
