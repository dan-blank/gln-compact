import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots
import AnabelianGeometry.Foundations.RigidGeometry.RobbaRing.GL2Factorization
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import AnabelianGeometry.Foundations.Statements.Correspondences.PowerSums

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences RamifiedWittVectors EulerProductAndPowerSums FunctionFieldLFunctionRoots

noncomputable section

abbrev Qpa (p : ℕ) [Fact p.Prime] : Type := PadicAlgCl p
end

end FermatCoverSystems
end G
end PadicSections
