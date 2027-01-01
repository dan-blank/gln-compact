import GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.ExpressionOnPlane
import GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations Maass Planes Filter Polynomial Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

def exchange {N N' : ℕ} (u : Fin N × Fin N') : Fin N × Fin N' := if h : u.2.1 < N ∧ u.1.1 < N' then (⟨_, h.1⟩, ⟨_, h.2⟩) else u

theorem exchange_exchange {N N'} (u : Fin N × Fin N') : exchange (exchange u) = u := by grind [exchange]

theorem exchange_mul {N N'} : let σ : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar := submatrix 1 exchange id; σ * σ = 1 := by
  ext u v : 1; simp only [submatrix_apply, mul_apply, one_apply, id, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp [exchange_exchange]

def below (N n : ℕ) : Matrix (Fin N) (Fin N) Qbar := diagonal fun u => if u < n then 1 else 0

theorem exchange_outside {N N' n : ℕ} (l : n ≤ N) (l' : n ≤ N') (b : Qbar) (I) : let σ : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar := submatrix 1 exchange id
    1 ⊗ₖ outside N' b I * σ * below N n ⊗ₖ below N' n = σ * outside N b I ⊗ₖ 1 * below N n ⊗ₖ below N' n := by
  intro σ
  have left (a : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar) u v : (σ * a) u v = a (exchange u) v := by simp [σ, mul_apply, one_apply]
  have right (a : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar) u v : (a * σ) u v = a u (exchange v) := by
    simp [σ, mul_apply, one_apply, Function.Involutive.eq_iff exchange_exchange]
  have z {u v : ℕ} (l : v < u) : (taylor b (X ^ v)).coeff u = 0 := coeff_eq_zero_of_natDegree_lt (by simpa)
  ext u v : 1
  simp only [below, diagonal_kronecker_diagonal, mul_diagonal, left, right]
  by_cases h : v.1 < n ∧ v.2 < n
  swap; grind
  rw [show exchange v = _ from dite_eq_left (by omega)]
  congr 1
  unfold exchange; split_ifs <;> simp only [kronecker_apply, kroneckerMap_apply, one_apply, outside, of_apply, Fin.ext_iff] <;> grind

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M M' : Width τ} [M.Linear] [M'.Linear] (F : Frame W M) (G : Frame W M') {s t ε : ℝ}

theorem rk_step_eq (b) (m : t ∈ Set.Icc 0 1) : rk (step F b t) = b.elim t fun _ => 1 - t := by
  cases b; exacts [F.rk_polys m.1 (by simpa using m.2), rk_step F _ m.1 m.2]

theorem dist_step (b) (m : s ∈ Set.Icc 0 1) (m' : t ∈ Set.Icc 0 1) : dist (step F b s) (step F b t) = |s - t| := by
  wlog l : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm, this m' m (by linarith)]
  rw [abs_of_nonpos (by linarith)]
  cases b
  · rw [dist_of_le (show step F none s ≤ step F none t from F.polys_mono l), rk_step_eq F _ m, rk_step_eq F _ m']; simp
  · rw [dist_comm, dist_of_le (step_anti F _ l), rk_step_eq F _ m, rk_step_eq F _ m']; simp

end RankTwoForms.Integers.Pascal.Intrinsic
