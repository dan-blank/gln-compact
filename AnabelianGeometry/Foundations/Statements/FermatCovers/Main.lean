import Mathlib
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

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
