import AnabelianGeometry.Foundations.Statements.FermatCovers.Main
import AnabelianGeometry.Foundations.Statements.OrbifoldLevels.Defs

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences PuncturedLineSections

noncomputable section

def Ge (p : ℕ) [Fact p.Prime] (g : G0 p) : Prop := ∀ c : k0 p, g (c : Ω0 p) = c
end

end FermatCoverSystems
end G
end PadicSections
