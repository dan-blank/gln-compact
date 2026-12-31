import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

noncomputable section

namespace PadicSections
namespace G

def AbsoluteGaloisCompact : Prop := ∀ (E : Type) [Field E], CompactSpace (HE.GK E)

def ConstantDegreeExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p],
  ∃ dg : HE.GK E → ProfiniteInteger, (∀ g, HE.CDegIs p g (dg g)) ∧ IsProfiniteDegree dg

end G
end PadicSections

end
