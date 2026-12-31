import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Defs
import GaussianModel.RankTwo.Automorphic.Ideals.Moments
import GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open Finset Filter Topology ComplexConjugate
open Automorphic (mem_primes weight_pos pnorm_pos two_le_pnorm tendsto_pnorm)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {g : Place F → ℝ} {c : Place F → ℕ → ℂ}

theorem Small.mul (h : Small c) {w : Place F → ℕ → ℂ} {C : ℝ} (b : ∀ v k, ‖w v k‖ ≤ C) : Small fun v k => w v k * c v k := by
  obtain ⟨r, ρ, m, l, t⟩ := h
  exact ⟨(C * r ·), ρ, m, fun v k => by rw [mul_assoc]; exact norm_mul_le_of_le (b v k) (l v k), by simpa [mul_pow, mul_sum] using t.const_mul (C ^ 2)⟩

end SteinbergRankThree.Analysis.Phase
