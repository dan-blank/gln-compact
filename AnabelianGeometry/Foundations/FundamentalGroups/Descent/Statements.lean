import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LevelPointProjections

open B FrattiniFrame LabelledGroupData DatumProjection

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def FramedObjectHypotheses (l m b : ℕ) {n s : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (P : Fin s → HPlace k L) : Prop :=
  IsAlgClosed k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧ l.Prime ∧
    (l : k) ≠ 0 ∧ Function.Injective S ∧ Function.Injective P ∧ (∀ a c, P a ≠ S c) ∧
    Function.Surjective nuS ∧ nuS.ker = frattiniSeries₂ (towerGaloisGroup₂ k L A l (Set.range S)) l m ∧
    IsPrimitiveRoot ze (l ^ b)

variable (k L A) in
def piLev (l m b j : ℕ) {n s : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (P : Fin s → HPlace k L) :
    (dat k L A l m b (j + 1) S nuS ze P).Gp →* (dat k L A l m b j S nuS ze P).Gp :=
  open Classical in
  if h : frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max (j + 1) m) ≤
      frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m) then
    QuotientGroup.map _ _ (MonoidHom.id _) h
  else 1

def LevelMapIsProjection : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l m b j n s : ℕ)
    (Q : Type) [Group Q] (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k)
    (P : Fin s → HPlace k L), FramedObjectHypotheses (A := A) l m b S nuS ze P →
    IsOpen (frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m + 1) : Set (towerGaloisGroup₂ k L A l (labelledPlaces S P))) →
    Down (dat k L A l m b (j + 1) S nuS ze P) (dat k L A l m b j S nuS ze P)
      (piLev k L A l m b j S nuS ze P) (groupFrattiniSeries _ l (max j m)) Set.univ

end LevelPointProjections
end G
end PadicSections
