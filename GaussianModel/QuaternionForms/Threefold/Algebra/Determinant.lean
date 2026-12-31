import GaussianModel.QuaternionForms.Threefold.Algebra.Stars
import GaussianModel.QuaternionForms.Threefold.Algebra.Cycles

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

variable {y : Pt B} [y.IsAnchored]

namespace Walls.Circles
variable {n : ℕ} {F : Family (Fin n) y} (ρ : Equiv.Perm (Fin n)) (f g : ∀ j, (F.V j).X → ℝ) {s s' : Finset (Fin n)} {l : Multiset (Fin n)} {P Q : Var y}

def edges {X : Type} (p : ∀ j, X → (F.V j).X) (l : Multiset (Fin n)) : Multiset (Form X) := l.map fun j => .mul (g j ∘ p j) (f (ρ j) ∘ p (ρ j))

def Has (s : Finset (Fin n)) (r : ℝ) : Prop := (∀ j ∈ s.val, j ∈ s ∧ ρ j ∈ s) ∧ ∃ P p Φ C, Part F s P p Φ C ∧ P.I Φ (edges ρ f g p s.val + C) = r

variable {f g}

end Walls.Circles

end QuaternionForms
