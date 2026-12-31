import Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.IntegralEntries
import Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.Main
namespace WeightedShifting
theorem intS_holds : ∀ s n, 0 < n → NonPolarizableAndCovers.J.InteriorClassesShiftFamilies s n := interior_of_vanishing fun [IwahoriModel.Rank] => NearbyCycles.vanishing
end WeightedShifting
