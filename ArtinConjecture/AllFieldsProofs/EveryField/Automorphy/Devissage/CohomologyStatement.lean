import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
import ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.Statements
import ArtinConjecture.GaloisFields.Assembly.BaseChange.ParametersAllPlaces
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison

def Step34J : Prop := DevissageAbsence → YZeroRes → BarKills → DualKills → CohBridge → CoefFacts → FieldEq → FixedCover → FrobMatch →
  SphExist → ArtinAllFieldsProofs.EfAuto.Step34

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
