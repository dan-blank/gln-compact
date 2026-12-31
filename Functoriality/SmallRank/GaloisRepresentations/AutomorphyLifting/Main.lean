import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
import Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main

namespace AutomorphyLifting
theorem spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of TwistedTraceFormula.spec
namespace E
theorem gal0Main : GaloisRepresentationExistsEveryRank := galoisRepresentationExistsEveryRank_holds (inp spec)
theorem towerDescent_holds_everyRank : TowerDescentEveryRank := tower_descent (inp spec)
end E
namespace X
theorem liftWMain : LiftW := lifting_any_weight spec
theorem liftMMain : LiftM := lifting_monodromy spec
end X
end AutomorphyLifting
