import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def yy (p : ℕ) [Fact p.Prime] : HE.Cl (RatFunc (ZMod p)) := algebraMap (RatFunc (ZMod p)) _ RatFunc.X
end AffineCurveCorrespondences
end G
end PadicSections
