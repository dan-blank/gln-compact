import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.CyclotomicFrobenius

universe u w

namespace PadicSections
namespace Y

structure S8Ring where
  O : Type u
  [cr : CommRing O]
  [dom : IsDomain O]
  [vr : ValuationRing O]
  [cz : CharZero O]

attribute [instance] S8Ring.cr S8Ring.dom S8Ring.vr S8Ring.cz

end Y
end PadicSections
