import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
/-! Part a, the statement: Weil's polynomial with its absolute values kills the torsion of `Pic` prime to the characteristic. Proved in `WeilKills.lean`. -/
noncomputable section
open PadicSections PadicSections.B Polynomial
namespace PadicSections.G.FrobeniusEigenvalueBound

/-- a. The characteristic polynomial of Frobenius on the torsion of `Pic` is integral, its roots have absolute value `√q`, and it kills that torsion. -/
def WeilKillsTorsion : Prop := ∀ (ℓ d : ℕ), ℓ.Prime → ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [CharP κ ℓ] [Field F] [Algebra κ F],
    (∀ x : κ, ∃ n : ℕ, 1 ≤ n ∧ x ^ (ℓ ^ n) = x) → IsFunField κ F → 1 ≤ d → ∀ s : ConstantPreservingAut₃ κ F,
    (∀ c : κ, s.σ (algebraMap κ F c) = algebraMap κ F (c ^ ℓ ^ d)) → (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∃ P : ℤ[X], P.Monic ∧ (∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = ((ℓ ^ d : ℕ) : ℝ)) ∧
      ∀ N : ℕ, ¬ ℓ ∣ N → ∀ x : Pic κ F, N • x = 0 → aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic κ F)) P x = 0
end PadicSections.G.FrobeniusEigenvalueBound
