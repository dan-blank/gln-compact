import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryLiftDeterminant
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
namespace TotallyRealModularity.FontaineLaffaille
theorem ordBox : OrdBox := (ordOf fun p _ => ⟨h1 p, rk2 p⟩).1
theorem flat : LocalCrystallineLiftSplit ∧ CrystallineReductionFlat := flatOf fun p _ => ⟨h1u p, rk2 p, triOf p (h1u p), ss p, u2 p⟩
theorem localCrystallineLiftSplit_holds : LocalCrystallineLiftSplit := flat.1
theorem boxFl : CrystallineReductionFlat := flat.2
end TotallyRealModularity.FontaineLaffaille
