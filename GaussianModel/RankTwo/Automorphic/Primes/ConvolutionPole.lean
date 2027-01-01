import GaussianModel.RankTwo.Automorphic.Primes.CorrelationResidues
import GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare

noncomputable section
namespace Automorphic
open Filter Topology Finset ComplexConjugate Primes
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {A : Tempered F} {f : Eigenform F}

variable (F) in
theorem Primes.higher {σ : ℝ} (h : 1 / 2 < σ) :
    Summable fun x : Place F × ℕ => if x.2 = 0 ∧ (pnorm x.1).Prime then 0 else (((pnorm x.1 ^ (x.2 + 1) : ℕ) : ℝ) ^ σ)⁻¹ := by
  have z : 0 < σ := by linarith
  have g : Summable fun k : ℕ => ((2 : ℝ) ^ σ)⁻¹ ^ (k - 1) :=
    (summable_nat_add_iff 1).1 (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two z)))
  refine (((summable_higher F h).add (summable_pnorm F (σ := σ * (2 : ℕ)) (by push_cast; linarith))).mul_of_nonneg g (fun _ => by dsimp; positivity)
    fun _ => by dsimp; positivity).of_nonneg_of_le (fun _ => by positivity) ?_
  rintro ⟨v, _ | k⟩
  · simp; positivity
  rw [ite_eq_right (by simp), Nat.cast_pow, ← Real.rpow_pow_comm (pnorm_pos v).le, Real.rpow_mul_natCast (pnorm_pos v).le, pow_add _ k 2, mul_inv_rev, inv_pow]
  dsimp only [Nat.add_one_sub_one]
  gcongr
  exacts [le_add_of_nonneg_left (by positivity), two_le_pnorm v]

end Automorphic
