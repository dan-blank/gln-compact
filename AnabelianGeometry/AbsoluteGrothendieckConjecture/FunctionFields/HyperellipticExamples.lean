import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CoveringStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.EveryGenusOccurs

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem instEx : EveryGenusOccurs k := fun g => in_instEx g

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
