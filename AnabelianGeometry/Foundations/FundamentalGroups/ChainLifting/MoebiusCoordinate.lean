import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusChainField

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData

variable {k : Type} [Field k]

def moebiusCoordinate (al be : Option k) (y : AlgebraicClosure (RatFunc k)) : AlgebraicClosure (RatFunc k) :=
  match al, be with
  | some a, some b => (y - algebraMap k _ a) / (y - algebraMap k _ b)
  | some a, none => y - algebraMap k _ a
  | none, some b => 1 / (y - algebraMap k _ b)
  | none, none => y

open Classical in
def moebiusPoint (al be : Option k) (s : Option k) : Option k :=
  match al, be, s with
  | some a, some b, some c => if c = b then none else some ((c - a) / (c - b))
  | some _, some _, none => some 1
  | some a, none, some c => some (c - a)
  | some _, none, none => none
  | none, some b, some c => if c = b then none else some (1 / (c - b))
  | none, some _, none => some 0
  | none, none, s => s

def ovr (l : ℕ) (al be : Option k) (S : Set (Option k)) : Set (Option k) :=
  {z0 | (z0 = none ∧ ∃ s ∈ S, moebiusPoint al be s = none) ∨
    ∃ c : k, z0 = some c ∧ ∃ s ∈ S, moebiusPoint al be s = some (c ^ l)}

inductive Chain (l : ℕ) {n : ℕ} (a : Fin n → Option k) :
    AlgebraicClosure (RatFunc k) → Set (Option k) → Prop
  | base : Chain l a (algebraMap (RatFunc k) _ RatFunc.X) (Set.range a)
  | step {y z : AlgebraicClosure (RatFunc k)} {S : Set (Option k)} {al be : Option k} :
      Chain l a y S → al ∈ S → be ∈ S → al ≠ be → z ^ l = moebiusCoordinate al be y →
      Chain l a z (ovr l al be S)

end MoebiusChainField

open MoebiusChainField SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

end G
end PadicSections
