import GaussianModel.QuaternionForms.Threefold.MooreDeterminant

noncomputable section
namespace QuaternionForms.Walls.Circles
open Finset Function Equiv

variable {n : ℕ} (ρ : Perm (Fin n)) {j k : Fin n}

def orbit (j : Fin n) : List (Fin n) := List.iterate ρ j (minimalPeriod ρ j)

theorem period_pos (j) : 0 < minimalPeriod ρ j := minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts j)

@[simp] theorem mem_orbit : k ∈ orbit ρ j ↔ ρ.SameCycle j k := by
  refine List.mem_iterate.trans ⟨fun ⟨m, _, e⟩ => ⟨m, e.symm⟩, fun h => ?_⟩
  obtain ⟨m, e⟩ := h.exists_nat_pow_eq
  exact ⟨_, Nat.mod_lt m (period_pos ρ j), e.symm.trans iterate_mod_minimalPeriod_eq.symm⟩

end QuaternionForms.Walls.Circles
