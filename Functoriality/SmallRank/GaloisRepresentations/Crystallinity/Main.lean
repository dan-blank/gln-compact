import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
namespace Crystallinity
theorem spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of TwistedTraceFormula.spec
theorem crW : CrW := CrystallinityAssembly.crW spec
end Crystallinity
