import Motives.AbelianVarieties.Weights.NumberField.InductionToRationals
import Motives.AbelianVarieties.Weights.NumberField.TraceSystems
import Motives.AbelianVarieties.Weights.NumberField.AbelSummation
import Motives.AbelianVarieties.Weights.Defs.PrimeSum
import Motives.AbelianVarieties.Weights.Defs.ClassFunction

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter Motives.Galois Asymptotics

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]

theorem primeSum_of_traceSum (T : TraceSumTheorem ℓ) : PrimeSumTheorem ℓ := by
  intro K M _ _ _ _ d w Q ρ S h hw
  let a (v) := -(Q v).nextCoeff / (Q v).leadingCoeff
  have ha : ∀ᶠ v in cofinite, a v = -(Q v).nextCoeff := (eventually_monic h).mono fun v hv => by simp [a, hv.1]
  have sum (e : M →+* ℂ) (v) : (rootsIn e (Q v)).sum = e (a v) := by
    by_cases h0 : Q v = 0
    · simp [rootsIn, a, h0]
    have := (IsAlgClosed.splits ((Q v).map e)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [Polynomial.nextCoeff_map e.injective, Polynomial.leadingCoeff_map] at this
    simp [a, this, rootsIn, h0]
  obtain ⟨galois, trace, C, small⟩ := hasTraces_system h hw
  simp only [sum]
  exact T K M w a _ ρ galois (fun ι => ((trace ι).and ha).mono fun v hv => hv.2 ▸ hv.1)
    ⟨C, (small.and ha).mono fun v hv => hv.2 ▸ hv.1⟩

end Weights.Field
