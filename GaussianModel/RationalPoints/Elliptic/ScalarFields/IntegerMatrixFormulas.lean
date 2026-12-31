import GaussianModel.Foundations.Classes.Metric
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub
variable {L L' : Lin} {ι : Type} [Finite ι]

inductive IntTerm : ∀ (ι : Type) [Finite ι], Type 1
  | var : IntTerm (Fin 4)
  | bot {ι : Type} [Finite ι] : IntTerm ι
  | inf {ι : Type} [Finite ι] : IntTerm ι → IntTerm ι → IntTerm ι
  | map {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → IntTerm ι → IntTerm κ
  | comap {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → IntTerm κ → IntTerm ι

namespace IntTerm

@[simp] def eval (X : L.Sub (Fin 4)) : ∀ {ι : Type} [Finite ι], IntTerm ι → L.Sub ι
  | _, _, var => X
  | _, _, @bot _ _ => ⊥
  | _, _, @inf _ _ s t => s.eval X ⊓ t.eval X
  | _, _, @map _ _ _ _ f t => (t.eval X).map f
  | _, _, @comap _ _ _ _ f t => (t.eval X).comap f

@[simp] theorem map_eval (φ : Hom L L') (t : IntTerm ι) (X : L.Sub (Fin 4)) : φ (t.eval X) = t.eval (φ X) := by
  induction t <;> simp [*]

theorem mem (t : IntTerm ι) (K : Class L) {X : L.Sub (Fin 4)} (h : K X) : K (t.eval X) := by
  induction t <;> rw [eval] <;> in_class

end IntTerm

structure IntRule where
  ι : Type
  [finite : Finite ι]
  lhs : IntTerm ι
  rhs : IntTerm ι

attribute [instance] IntRule.finite

def IntRule.Holds (r : IntRule) (X : L.Sub (Fin 4)) : Prop := r.lhs.eval X ≤ r.rhs.eval X

end GaussianFoundations.Points
