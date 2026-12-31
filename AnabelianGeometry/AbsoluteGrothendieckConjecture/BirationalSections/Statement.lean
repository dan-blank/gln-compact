import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Defs
namespace AbsoluteGrothendieck.BirationalSectionLocalPoints
open AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

abbrev Kb (k K : Type) [Field k] [Field K] [Algebra k K] : Type := algebraicClosure k (AlgebraicClosure K)

end
end AbsoluteGrothendieck.BirationalSectionLocalPoints
