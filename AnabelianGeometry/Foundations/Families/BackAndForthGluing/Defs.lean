import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CurveSequenceStatements

open B FrattiniFrame LabelledGroupData LevelPointProjections

structure Curve (p l m b n s : ℕ) (Q : Type) [Group Q] where
  k : Type
  L : Type
  A : Type
  [fk : Field k]
  [fL : Field L]
  [akL : Algebra k L]
  [fA : Field A]
  [aLA : Algebra L A]
  S : Fin n → HPlace k L
  nu : towerGaloisGroup₂ k L A l (Set.range S) →* Q
  ze : k
  P : Fin s → HPlace k L
  hyp : FramedObjectHypotheses (A := A) l m b S nu ze P ∧ CharP k p ∧ p.Prime

attribute [instance] Curve.fk Curve.fL Curve.akL Curve.fA Curve.aLA

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

end CurveSequenceStatements
end G
end PadicSections
