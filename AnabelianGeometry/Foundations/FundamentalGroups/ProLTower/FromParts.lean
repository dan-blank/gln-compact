import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CountAtEveryPlace
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.GeometricSubgroup
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Surjectivity
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Frobenius
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Lifting
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Hyperbolicity

noncomputable section

namespace PadicSections
namespace G
namespace TowerComparisonFromParts

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPlaceCountReduction

theorem br2_of_parts (h1 : TowerStable) (h4 : TowerRestrictionKernel₃) (h3 : PlacesOverExcludedFinite) (h9 : TowerCountAtEveryPlace) : GeometricFunctionFieldTowerExists :=
  br2_of h1 CompositumFunctionField.pFun h3 h4 TowerRestrictionSurjective.pSurj TowerFrobenius.pFrob (CompositumHyperbolicity.pHyp_of h3) TowerAutomorphismLift.pLift h9 towerComparisonWithTopology_holds

end TowerComparisonFromParts
end G
end PadicSections
