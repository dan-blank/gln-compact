import Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.CasimirPositivity
section
namespace AutomorphicTensorProduct
variable (C : Core) (O : TensorProductIngredients)
include C O
theorem w2' : W2 := w2 C.gl C.tt O.te O.hilbertNinetyTame₂ O.cs O.tens O.g2 O.rk (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)
theorem hilbertNinetyBaseFields_holds : HilbertNinetyBaseFields := hilbertNinetyBaseFields_of_principalSeries C.gl O.bct O.term O.keep O.dw (wildClassAuxiliaryPair_holds C.gl O.gb O.te (w2' C O) O.tens O.ct O.b7u
  (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)) O.hilbertNinetyPrincipalSeries₂
end AutomorphicTensorProduct
end
