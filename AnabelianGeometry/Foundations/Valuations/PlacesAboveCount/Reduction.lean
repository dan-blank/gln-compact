import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs
import AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def ValuationSubringsConjugate : Prop :=
  ∀ (K : Type) [Field K] (E : IntermediateField K (HE.Cl K)) (s s' : ValuationSubring (HE.Cl K)),
    s.comap E.val.toRingHom = s'.comap E.val.toRingHom →
    ∃ g : HE.GK K, (∀ x ∈ E, g x = x) ∧ HE.act g s = s'

def InertiaFixesConstants₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)), HE.InertAt g s → ∀ c ∈ HE.kSet (K := K) p, g c = c

end G
end PadicSections
