import Functoriality.TensorProducts.Statements.TensorProducts
import Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Functoriality.SmallRank.Statements.MaassForms.ModerateGrowth
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
import Functoriality.SmallRank.Statements.MaassForms.SatoTate
namespace AutomorphicRepresentation
def Parent : Prop := Functoriality ∧ ((MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod) ∧ GT.Main ∧ GT.MainMod ∧
  RamanujanSelberg.TotallyRealFunctorialityTheorem ∧ ArtinSatoTate.Artin ∧ ArtinSatoTate.Dedekind ∧ ArtinSatoTate.SatoTate
def Joint : Prop := Parent ∧ TensorProductsAdmissible ∧ RecUnique ∧ LanglandsConv
end AutomorphicRepresentation
