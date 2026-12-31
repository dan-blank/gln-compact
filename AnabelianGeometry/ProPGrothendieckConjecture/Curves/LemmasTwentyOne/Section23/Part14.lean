import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
variable [CharZero k] [IsAlgClosed k]
variable [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] {A P : Place k F} {f g x y : F} {δ : Derivation k F F} {n : ℤ}
variable (δ) in
structure w1G : Prop where
  g : gen k F = 1
  r : ∀ (V : Place k F), ∀ f ∈ V.1, δ f ∈ V.1
  s : ∀ (V : Place k F) f, ord V f ≠ 0 → δ f ≠ 0 ∧ ord V (δ f) = ord V f - 1
end ProPGrothendieck.CurveTowers.U
