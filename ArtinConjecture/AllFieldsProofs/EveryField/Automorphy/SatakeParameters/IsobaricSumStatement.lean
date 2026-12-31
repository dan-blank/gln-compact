import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.UnitarityStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.TwistStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CuspFormStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CardinalityStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.FrobeniusStatement
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.ElementarySymmetricStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField

def Step5J : Prop := S5Unit → S5Twist → S5Form → S5Card → S5Frob → S5Esymm → Step5

end ArtinAllFieldsProofs.EfAuto
