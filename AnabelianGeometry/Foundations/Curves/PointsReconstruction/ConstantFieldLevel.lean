import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelationOnLevels
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section
namespace PadicSections
namespace G
open B

def AkM (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Subfield (M ka K l) :=
  Subfield.closure {c | IsConstM c}

theorem constantField_le_fixK {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l)) :
    AkM ka K l ≤ (FixedFieldInfDelta H).toSubfield := by
  refine Subfield.closure_le.mpr ?_
  intro c hc g
  exact g.2.2 c hc

def ConstantsInclusion {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l)) :
    AkM ka K l →+* FixedFieldInfDelta H :=
  Subfield.inclusion (constantField_le_fixK H)

end G
end PadicSections

end
