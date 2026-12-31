import Mathlib
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.MarkedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace OpenFrattiniSequence

open B FrattiniFrame LabelledGroupData LevelPointProjections CurveSequenceStatements

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem l_ne_p (c : Curve p l m b n s Q) : l ≠ p := by
  obtain ⟨⟨-, -, -, -, -, hl, -⟩, hp, -⟩ := c.hyp
  intro h
  subst h
  exact hl (CharP.cast_eq_zero c.k l)

end OpenFrattiniSequence
end G
end PadicSections
