import Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open NumberField
namespace AutomorphicRepresentation
def TensorAll (F : Type) [Field F] [NumberField F] (rec : LocalCorrespondence.Rec) : Prop :=
  ∀ n n' (π : Rep F n) (π' : Rep F n'), π.Cuspidal → π'.Cuspidal →
    ∃ (φ : Fam F n) (φ' : Fam F n') (ψ : Fam F (n * n')) (P : Rep F (n * n')),
      π.Rec rec φ ∧ π'.Rec rec φ' ∧ φ.IsTensorFamily φ' ψ ∧ P.Rec rec ψ
def TensorProductsAdmissible : Prop := LocalCorrespondence.LLC ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → TensorAll F rec
end AutomorphicRepresentation
