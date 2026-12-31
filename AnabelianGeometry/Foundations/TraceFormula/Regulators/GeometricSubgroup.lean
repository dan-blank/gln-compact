import AnabelianGeometry.Foundations.TraceFormula.Regulators.Statement
import AnabelianGeometry.Foundations.Statements.FermatCovers.WittVectorEmbedding
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.OpenGraph
import AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.Statements.FermatCovers.Systems

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open B HR AffineCurveCorrespondences FermatCoverSystems RamifiedWittVectors EulerProductAndPowerSums FunctionFieldLFunctionRoots MarkedLineTower₂ Classical

section
variable (p : ℕ) [Fact p.Prime] (E : IntermediateField (K0 p) (Ω0 p))

def Γ : Set (G0 p) := {g | g ∈ E.fixingSubgroup ∧ Ge p g}

end

end TowerRegulators
end G
end PadicSections
