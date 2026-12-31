import Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
noncomputable section
namespace ArtinSatoTate
theorem wtE : WtE :=
  ⟨Wt.wtP_tenP, fun _ _ => ⟨Wt.card_par, Wt.wt_one, .of_forall (Wt.sa_one AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds),
    Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds⟩⟩
end ArtinSatoTate
