import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.MarkedSystems
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Commutator.Basic

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open scoped commutatorElement

instance center_commGroup (G : Type) [Group G] : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
