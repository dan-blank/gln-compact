import AnabelianGeometry.SectionConjecture.Jacobians.PicardDivisors
import AnabelianGeometry.SectionConjecture.Jacobians.PicardVariety
import AnabelianGeometry.SectionConjecture.Jacobians.IdealSheafIsomorphisms
import AnabelianGeometry.SectionConjecture.Jacobians.IdealOfAPoint


namespace SectionsAndComplements.Jac
open Picard

theorem picard (hv : StValue) (hm : StModel) (hd : StDivisor) : StPicard := picard_of picVariety picRatio picLocal hv hm hd

end SectionsAndComplements.Jac
