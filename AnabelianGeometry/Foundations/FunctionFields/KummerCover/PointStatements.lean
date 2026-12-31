import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.GlobalCover

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.B

def FiniteNonunitPlaces : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsFunField K F → ∀ f : F, f ≠ 0 →
    Set.Finite {W : HPlace K F | W.1.valuation f ≠ 1}

def DivisorIsMultiple : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsFunField K F → ∀ (n : ℕ) (f : F), f ≠ 0 →
    OrderDivisibleEverywhere (K := K) n f → ∃ D : HDiv K F, IsDivOf K F f (n • D)

end H
end PadicSections
