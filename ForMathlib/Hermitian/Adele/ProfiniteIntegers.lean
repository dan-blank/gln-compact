import ForMathlib.Compatibility02.Lemmas
import ForMathlib.Compatibility02.LemmasPart02
later_mathlib

noncomputable section

instance Nat.Primes.fact_prime (l : Nat.Primes) : Fact l.1.Prime := ⟨l.2⟩

def ProfiniteInt : Type := ∀ l : Nat.Primes, ℤ_[l]
deriving CommRing, CharZero, TopologicalSpace, IsTopologicalRing, CompactSpace, T2Space

namespace ProfiniteInt

instance : Module.IsTorsionFree ℤ ProfiniteInt :=
  inferInstanceAs (Module.IsTorsionFree ℤ (∀ l : Nat.Primes, ℤ_[l]))

variable {N N' : ℕ} [NeZero N] [NeZero N'] {x y : ProfiniteInt}

end ProfiniteInt
