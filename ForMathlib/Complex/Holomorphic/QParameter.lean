import ForMathlib.Compatibility02.Lemmas

open Complex Filter Metric Set Topology
open scoped Real

namespace Complex

instance instNeBotComapRealImAtTop : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective

end Complex
