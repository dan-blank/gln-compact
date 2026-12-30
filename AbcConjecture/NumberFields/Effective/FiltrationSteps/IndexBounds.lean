module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat
open AbcFoundations.Heights.Setup (supp)

namespace PIndex

theorem log_mul_eq_sum (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supp m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_log_le {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem exponent_nonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

end PIndex

end AbcNumberFields.E.Steps
