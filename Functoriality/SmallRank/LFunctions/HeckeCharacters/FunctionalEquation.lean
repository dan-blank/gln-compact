import Functoriality.SmallRank.LFunctions.HeckeCharacters.UnitaryCharacters
import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
import Functoriality.SmallRank.LFunctions.LandauLemma.Nonvanishing
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter SymmetricPowerDeduction.Loc Complex
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.H
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {χ χ' : AutomorphicRepresentationsGL.Hecke K.K}
lemma IsUnitaryHeckeCharacter₈.mul (u : IsUnitaryHeckeCharacter₈ χ) (u' : IsUnitaryHeckeCharacter₈ χ') : IsUnitaryHeckeCharacter₈ (χ.hmul χ') := fun x => by
  rw [show ((χ.hmul χ').χ x : ℂ) = χ.χ x * χ'.χ x from rfl, norm_mul, u, u', one_mul]
end LocalCoefficients.GlobalHeckeLFunctions
