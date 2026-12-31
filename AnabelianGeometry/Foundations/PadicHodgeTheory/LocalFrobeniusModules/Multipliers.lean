import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.BilateralSums

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

structure UntiltData (p : ℕ) [Fact p.Prime] {P : Type} [Field P] (R : ValuedFrobeniusRingDatum p P) where
  F : Type
  [fl : Field F]
  w : AddValuation F (WithTop ℚ)
  θ : R.B →+* F
  ρ : ℚ

attribute [instance] UntiltData.fl

variable {p} in
def UntiltData.sh {R : ValuedFrobeniusRingDatum p P} (U : UntiltData p R) (x : P) : U.F := U.θ (R.j (tm p x))

def IsPrimitiveDegreeOne (ρ : ℚ) (u : WittFractionField p P) : Prop :=
  u ∈ WittDigitsVanishBelow p 0 ∩ RadiusValuationAtLeast p ι 0 0 ∧ vv ι (dg p u 0) = (ρ : WithTop ℚ) ∧ vv ι (dg p u 1) = (0 : WithTop ℚ)

def T1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  (∀ (ρ₀ : ℚ) (f : ℕ) (R : ValuedFrobeniusRingDatum p P), 1 ≤ f → R.IsNormCompletion p ι ρ₀ →
  (∀ b : WittFractionField p P, ∀ a ∈ TwistedFrobeniusEigenvectors p f R 1 b, IsUnitWithoutZerosBeyondRadius p ι ρ₀ b → a ≠ 0 → ∀ ρ₁ > ρ₀,
    ∃ (ρ : ℚ) (u : WittFractionField p P), ρ₁ ≤ ρ ∧ ρ < (p : ℚ) ^ f * ρ₁ ∧ IsPrimitiveDegreeOne p ι ρ u ∧ R.j u ∣ a))

end Loc
end G
end PadicSections
