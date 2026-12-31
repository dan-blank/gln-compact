import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (N : ℕ)
abbrev K0 : Type := RatFunc (ZMod p)
abbrev Ω0 : Type := HE.Cl (K0 p)
end
end

end FermatCoverSystems
end G
end PadicSections
