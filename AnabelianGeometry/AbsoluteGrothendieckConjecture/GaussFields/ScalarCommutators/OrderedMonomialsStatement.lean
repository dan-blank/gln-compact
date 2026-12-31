import Mathlib

namespace AbsoluteGrothendieck.GaussFields.ScalarCommutators

def orderedMonomial {R : Type*} [Monoid R] {h q : ℕ} (V : Fin h → R) (a : Fin h → ZMod q) : R :=
  (List.ofFn fun i => V i ^ (a i).val).prod

def lowerTriangularBilinForm {h q : ℕ} (ψ : Fin h → Fin h → ZMod q) (a b : Fin h → ZMod q) : ZMod q :=
  ∑ i, ∑ l, if l < i then ψ i l * a i * b l else 0

def orderedMonomialMulFormula : Prop :=
  ∀ (h q : ℕ) (R : Type) [Monoid R] (V : Fin h → R) (w : R) (ψ : Fin h → Fin h → ZMod q),
    0 < q → w ^ q = 1 → (∀ x : R, w * x = x * w) → (∀ i, V i ^ q = 1) →
    (∀ i l, l < i → V i * V l = w ^ (ψ i l).val * (V l * V i)) →
    ∀ a b : Fin h → ZMod q, orderedMonomial V a * orderedMonomial V b = w ^ (lowerTriangularBilinForm ψ a b).val * orderedMonomial V (a + b)

end AbsoluteGrothendieck.GaussFields.ScalarCommutators
