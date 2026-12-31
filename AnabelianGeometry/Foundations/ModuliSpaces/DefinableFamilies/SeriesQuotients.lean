import Mathlib
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical

def HasFinitePeriodicPoints {A : Type} (φ : Equiv.Perm A) : Prop := ∀ j : ℕ, 1 ≤ j → (fixedPoints ⇑(φ ^ j)).Finite
def fb {A Y : Type} (φ : Equiv.Perm A) (a : A → Y) (j : ℕ) (y : Y) : ℤ := ({x | (φ ^ j) x = x ∧ a x = y}.ncard : ℤ)
def DworkCongruentTo {R : Type} [CommRing R] (p : ℕ) (w : ℕ → R) (r : R) : Prop := ∀ j, 1 ≤ j → (p : R) ^ (padicValNat p j + 1) ∣ w j - r
def Rec {R : Type} [CommRing R] (w h : ℕ → R) : Prop :=
  h 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → (i : R) * h i = ∑ n ∈ Finset.Icc 1 i, w n * h (i - n)
end FixedPointSeriesCongruence
end G
end PadicSections
