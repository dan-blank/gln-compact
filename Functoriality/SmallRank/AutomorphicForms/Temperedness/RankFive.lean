import Functoriality.SmallRank.AutomorphicForms.TensorProducts.UnipotentTypes
import Functoriality.SmallRank.Assembly.TensorProducts.SymmetricPowers
import Functoriality.SmallRank.AutomorphicForms.Temperedness.InertPlaces
import Functoriality.SmallRank.LFunctions.Asai.Main
namespace CMBaseChange
open AutomorphicTensorProduct
theorem temperedAlmostEverywhereRankFive_holds (C : Core) : TemperedAlmostEverywhereRankFive := temperedAlmostEverywhereRankFive_of_asai C.gl fl (t1n C.gl (finalT1 C)) (uniformExponent_holds C) asH
theorem ramanujan_almost_all_rank_le_five (C : Core) : TensorProductLocalParameters.Del 5 := del_of C (temperedAlmostEverywhereRankFive_holds C)
end CMBaseChange
