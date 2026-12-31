import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences RamifiedWittVectors FunctionFieldLFunctionRoots

noncomputable section

abbrev Qpa (p : ℕ) [Fact p.Prime] : Type := PadicAlgCl p
end

end FermatCoverSystems
end G
end PadicSections
