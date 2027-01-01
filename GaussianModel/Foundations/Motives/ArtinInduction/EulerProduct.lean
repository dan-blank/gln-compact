import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import GaussianModel.Foundations.Motives.Arithmetic.Angles

noncomputable section
namespace GaussianFoundations.Motives.Induction
open Complex Filter Set
open Nat (Primes)
variable {a b : Primes → ℕ → ℂ} {s : ℂ}

variable {A : Primes → Multiset ℂ} {n : ℕ}

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {N : ℕ} {g : ℕ → G} {φ : G → ℂ}

theorem bounded (c : Continuous φ) (g : ℕ → G) : ∃ C, ∀ (p : Primes) (k : ℕ), ‖φ (g p ^ (k + 1))‖ ≤ C :=
  (c.bounded_above_of_compact_support (.of_compactSpace _)).imp fun _ h _ _ => h _

open scoped Matrix.Norms.L2Operator in
theorem norm_root (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (g) : ∀ z ∈ (π g).charpoly.roots, ‖z‖ ≤ 1 := fun z m => not_lt.1 fun l => by
  obtain ⟨C, le⟩ := (map_continuous π).bounded_above_of_compact_support (.of_compactSpace _)
  obtain ⟨k, h⟩ := pow_unbounded_of_one_lt (C * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) l
  have := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow _ k (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m)))
  rw [norm_pow, ← map_pow] at this
  exact h.not_ge (this.trans (by gcongr; exact le _))

end Induction

end GaussianFoundations.Motives
