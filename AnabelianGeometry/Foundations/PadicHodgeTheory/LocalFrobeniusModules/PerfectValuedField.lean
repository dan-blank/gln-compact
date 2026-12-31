import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def HasDenominatorDvdPow (e : ℤ) (r : ℚ) : Prop := ∃ n : ℤ, r * (p : ℚ) ^ e = n

def IsCompletedPerfection : Prop := Finite κ ∧ ∀ x : HahnSeries ℚ κ, x ∈ ι.range ↔
  (∀ r ∈ x.support, ∃ e, HasDenominatorDvdPow p e r) ∧ ∀ N : ℚ, {r ∈ x.support | r < N}.Finite

def vv (x : P) : WithTop ℚ := (ι x).orderTop

abbrev WittFractionField (P : Type) [Field P] : Type := FractionRing (WittVector p P)

def tm (x : P) : WittFractionField p P := algebraMap (WittVector p P) _ (WittVector.teichmuller p x)

def fb : WittFractionField p P ≃+* WittFractionField p P := WittVector.FractionRing.frobenius p P

def Dgt (x : WittFractionField p P) (a : ℤ → P) : Prop := ∃ (m : ℕ) (w : WittVector p P),
  (p : WittFractionField p P) ^ m * x = algebraMap _ _ w ∧ (∀ r : ℕ, w.coeff r = a ((r : ℤ) - m) ^ p ^ r) ∧
  ∀ r : ℤ, r < -(m : ℤ) → a r = 0

def dg (x : WittFractionField p P) : ℤ → P := Classical.epsilon (Dgt p x)

def WittDigitsVanishBelow (r₀ : ℤ) : Set (WittFractionField p P) := {x | ∀ r < r₀, dg p x r = 0}

def RadiusValuationAtLeast (ρ c : ℚ) : Set (WittFractionField p P) := {x | ∀ r : ℤ, ((c - r * ρ : ℚ) : WithTop ℚ) ≤ vv ι (dg p x r)}

def IsUnitWithoutZerosBeyondRadius (ρ : ℚ) (b : WittFractionField p P) : Prop :=
  b ∈ WittDigitsVanishBelow p 0 ∧ ∃ c : ℚ, vv ι (dg p b 0) = (c : WithTop ℚ) ∧ b ∈ RadiusValuationAtLeast p ι ρ c

end Loc
end G
end PadicSections
