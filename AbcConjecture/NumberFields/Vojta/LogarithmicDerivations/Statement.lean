module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Extend
open Polynomial Bertini

structure Spot (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : Point K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] Spot.field

end AbcNumberFields.V.Extend
