import GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Primes

namespace FiniteCoverTheory.DivisibilityMarkings
variable {I : Index} {X : Type*} [Plots I X]

theorem Family.mean_linear (s : Family X) : (∀ a, (s.mean fun _ => a) = a) ∧
    (∀ f g : X → I.K, Internal f → Internal g → (s.mean fun x => f x + g x) = s.mean f + s.mean g ∧
      (s.mean fun x => f x - g x) = s.mean f - s.mean g) ∧
    (∀ (f : X → I.K) a, Internal f → (s.mean fun x => a * f x) = a * s.mean f ∧
      (s.mean fun x => f x * a) = s.mean f * a ∧ (s.mean fun x => f x / a) = s.mean f / a) ∧
    ∀ f : X → I.K, Internal f → (s.mean fun x => -f x) = -s.mean f :=
  ⟨s.mean_const, fun _ _ _ _ => ⟨s.mean_add, s.mean_sub⟩, fun _ a _ => ⟨s.mean_const_mul a, s.mean_mul_const a, s.mean_div a⟩,
    fun _ _ => s.mean_neg⟩

end FiniteCoverTheory.DivisibilityMarkings
