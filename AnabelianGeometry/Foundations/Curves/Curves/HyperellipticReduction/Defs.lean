import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

section Voc

variable {Om : Type u} [Field Om] (O : ValuationSubring Om) {F : Type u} [Field F] [Algebra Om F]
  {f : Om[X]}

def IsCoordinateDifference (C : KCurve Om F f) (g : ℕ) (A B : PadicSections.B.HPlace Om F) (d : Om) : Prop :=
  (∃ a b a' b' : O, C.IsFirstChartPoint A a b ∧ C.IsFirstChartPoint B a' b' ∧
    IsLocalRing.residue O a = IsLocalRing.residue O a' ∧
    IsLocalRing.residue O b = IsLocalRing.residue O b' ∧
    ((IsLocalRing.residue O b ≠ 0 ∧ d = (a : Om) - a') ∨
      (IsLocalRing.residue O b = 0 ∧ d = (b : Om) - b'))) ∨
  (∃ u w u' w' : O, C.IsSecondChartPoint g A u w ∧ C.IsSecondChartPoint g B u' w' ∧
    IsLocalRing.residue O u = 0 ∧ IsLocalRing.residue O u' = 0 ∧
    IsLocalRing.residue O w = IsLocalRing.residue O w' ∧
    ((IsLocalRing.residue O w ≠ 0 ∧ d = (u : Om) - u') ∨
      (IsLocalRing.residue O w = 0 ∧ d = (w : Om) - w')))

def IsGenericBasePoints (C : KCurve Om F f) (g : ℕ) (R : Fin g → PadicSections.B.HPlace Om F) : Prop :=
  g = 1 ∨ ∃ a b : Fin g → O, (∀ i, C.IsFirstChartPoint (R i) (a i) (b i)) ∧
    (∀ i, IsLocalRing.residue O (b i) ≠ 0) ∧ Function.Injective (fun i => IsLocalRing.residue O (a i))

def S1NormLe (C : KCurve Om F f) (g : ℕ) (R : Fin g → PadicSections.B.HPlace Om F) (a : PadicSections.B.Pic Om F)
    (r : O.ValueGroup) : Prop :=
  ∃ (P : Fin g → PadicSections.B.HPlace Om F) (e : Fin g → Om),
    a = DivisorClass₂ (∑ i, (Finsupp.single (P i) 1 - Finsupp.single (R i) 1)) ∧
      ∀ i, IsCoordinateDifference O C g (P i) (R i) (e i) ∧ O.valuation (e i) ≤ r

end Voc

end K
end PadicSections

end
