import Mathlib

namespace PadicSections

structure VectorNetData (k : Type) [Field k] where
  X : Type
  Red : (Fin 3 → k) → Prop
  Red_ne : ∀ s, Red s → s ≠ 0
  Red_cone : ∀ s (c : k), c ≠ 0 → Red s → Red (c • s)
  l : X → Module.Dual k (Fin 3 → k)
  l_ne : ∀ x, l x ≠ 0
  sx : X → Fin 3 → k
  point_ne_zero₂ : ∀ x, sx x ≠ 0
  point_on_line : ∀ x, l x (sx x) = 0
  RedX : X → (Fin 3 → k) → Prop
  RedX_on : ∀ x s, RedX x s → l x s = 0 ∧ s ≠ 0
  RedX_cone : ∀ x s (c : k), c ≠ 0 → RedX x s → RedX x (c • s)
  nonred : ∀ s, s ≠ 0 → ¬ Red s → ∃ x, ∃ c : k, s = c • sx x
  redX_of_red : ∀ x s, l x s = 0 → Red s → RedX x s
  finite_exceptional_points : {x | ¬ RedX x (sx x)}.Finite
  De : MvPolynomial (Fin 3) k
  Form_irreducible : Irreducible De
  Form_homogeneous_degree : ∃ d, 2 ≤ d ∧ De.IsHomogeneous d
  Form_vanishes_at_point : ∀ x, MvPolynomial.eval (sx x) De = 0
  Form_divisibility : ∀ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) →
    {x | MvPolynomial.eval (sx x) F = 0}.Infinite → De ∣ F

end PadicSections
