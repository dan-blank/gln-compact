import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.BoundStatements
import AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace LevelZeroFinitenessProof

open B FrattiniFrame LabelledGroupData FrattiniQuotientBounds

lemma l_ne_p {k : Type} [Field k] {p l : ℕ} [CharP k p] (h : (l : k) ≠ 0) : l ≠ p := by
  rintro rfl
  exact h (CharP.cast_eq_zero k l)

end LevelZeroFinitenessProof
end G
end PadicSections
