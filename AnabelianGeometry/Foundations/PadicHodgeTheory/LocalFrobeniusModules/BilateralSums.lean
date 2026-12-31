import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TwistedFrobeniusOperator

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

def B0 (ρ₀ : ℚ) : Set (WittFractionField p P) := {x | ∀ ρ > ρ₀, ∃ c, x ∈ RadiusValuationAtLeast p ι ρ c}

structure ValuedFrobeniusRingDatum (p : ℕ) [Fact p.Prime] (P : Type) [Field P] where
  B : Type
  [cr : CommRing B]
  j : WittFractionField p P → B
  ψ : B →+* B
  v : ℚ → AddValuation B (WithTop ℚ)

attribute [instance] ValuedFrobeniusRingDatum.cr

def ConvergesAtAllLargerRadii (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P) (s : ℕ → R.B) (t : R.B) : Prop :=
  ∀ ρ > ρ₀, ∀ n : ℚ, ∀ᶠ i in Filter.atTop, (n : WithTop ℚ) ≤ R.v ρ (s i - t)

def ValuedFrobeniusRingDatum.IsNormCompletion (ρ₀ : ℚ) (R : ValuedFrobeniusRingDatum p P) : Prop := 0 < ρ₀ ∧ R.j 1 = 1 ∧
  (∀ x ∈ B0 p ι ρ₀, R.ψ (R.j x) = R.j ((fb p).symm x) ∧
    ∀ y ∈ B0 p ι ρ₀, R.j (x + y) = R.j x + R.j y ∧ R.j (x * y) = R.j x * R.j y) ∧
  (∀ ρ > ρ₀, (∀ x ∈ B0 p ι ρ₀, ∀ c : ℚ, (c : WithTop ℚ) ≤ R.v ρ (R.j x) ↔ x ∈ RadiusValuationAtLeast p ι ρ c) ∧
    ∀ s, (R.v ρ s = ⊤ → s = 0) ∧ p • R.v ρ (R.ψ s) = R.v ((p : ℚ) * ρ) s) ∧
  (∀ s, ∃ x : ℕ → WittFractionField p P, (∀ i, x i ∈ B0 p ι ρ₀) ∧ ConvergesAtAllLargerRadii p ρ₀ R (fun i => R.j (x i)) s) ∧
  ∀ s : ℕ → R.B, ConvergesAtAllLargerRadii p ρ₀ R (fun i => s (i + 1) - s i) 0 → ∃ t, ConvergesAtAllLargerRadii p ρ₀ R s t

def TwistedFrobeniusEigenvectors (f : ℕ) (R : ValuedFrobeniusRingDatum p P) (d : ℕ) (b : WittFractionField p P) : Set R.B :=
  {s | s = (⇑R.ψ)^[f] (R.j ((p : WittFractionField p P) ^ d / b) * s)}

end Loc
end G
end PadicSections
