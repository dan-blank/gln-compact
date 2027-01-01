import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevSmallDegreeRoots
open Polynomial

def rt (k : Type) [Field k] (N : ℕ) : Finset k := by
  classical exact ((X ^ N - X : k[X]).roots.toFinset)

theorem mem_powFixedRoots_iff {k : Type} [Field k] {N : ℕ} (hN : 1 < N) (c : k) : c ∈ rt k N ↔ c ^ N = c := by
  classical
  unfold rt
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k hN)]
  simp [sub_eq_zero]

end ChebotarevSmallDegreeRoots
end G
end PadicSections
