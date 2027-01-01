import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements

noncomputable section

namespace PadicSections
namespace G
namespace CountableModels

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections

structure Mod (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] where
  k1 : Type
  L1 : Type
  A1 : Type
  [fk1 : Field k1]
  [fL1 : Field L1]
  [fA1 : Field A1]
  [a1 : Algebra k1 K]
  [a2 : Algebra k1 L1]
  [a3 : Algebra L1 L]
  [a4 : Algebra k1 L]
  [t1 : IsScalarTower k1 K L]
  [t2 : IsScalarTower k1 L1 L]
  [a5 : Algebra L1 A1]
  model : IsModel k1 K L1 L
  cnt : Countable k1
  clA : IsAlgClosed A1 ∧ Algebra.IsAlgebraic L1 A1
  jA : A1 →+* A
  jOver : ∀ x : L1, jA (algebraMap L1 A1 x) = algebraMap L A (algebraMap L1 L x)
  e : HPlace k1 L1 → HPlace K L
  he : ∀ x, Over x (e x)

attribute [instance] Mod.fk1 Mod.fL1 Mod.fA1 Mod.a1 Mod.a2 Mod.a3 Mod.a4 Mod.t1 Mod.t2 Mod.a5

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A]

end CountableModels
end G
end PadicSections
