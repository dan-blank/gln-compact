import Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
open NumberField IntermediateField
namespace AutomorphicRepresentation
def Transfers (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (rec : LocalCorrespondence.Rec) : Prop :=
  Induction F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) K ∧ BaseChange F rec (Automorphic rec fun rec _ _ _ _ => Rep.Rec rec) K
end AutomorphicRepresentation
