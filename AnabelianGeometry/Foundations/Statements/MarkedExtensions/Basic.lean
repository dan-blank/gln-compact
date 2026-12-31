import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂

structure MarkedExtension (K : Type) [Field K] (n : ℕ) where
  E : Type
  [g : Group E] [t : TopologicalSpace E] [tg : IsTopologicalGroup E] [cp : CompactSpace E] [h2 : T2Space E] [td : TotallyDisconnectedSpace E]
  π : E →* HE.GK K
  c : Fin n → π.ker
attribute [instance] MarkedExtension.g MarkedExtension.t MarkedExtension.tg MarkedExtension.cp MarkedExtension.h2 MarkedExtension.td
end PuncturedLineSections
end G
end PadicSections
