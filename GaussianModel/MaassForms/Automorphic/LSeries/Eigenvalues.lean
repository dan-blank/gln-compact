import GaussianModel.MaassForms.Automorphic.LSeries.CuspDecay

noncomputable section
namespace Maass.Statement
open Automorphic.Series
open UpperHalfPlane hiding I
variable {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} {y : ℝ}

theorem IsCuspForm.coeff_zero (h : IsCuspForm N f) (z : N ≠ 0) (y : ℝ) : coeff f 0 y = 0 := by
  have := h.isPeriodic.continuous
  have e := (h.isPeriodic.periodic y).intervalIntegral_add_zsmul_eq N 0 fun _ _ => Continuous.intervalIntegrable (by fun_prop) ..
  have k := h.cuspidal 1 (pt 0 y)
  simp only [one_smul, vadd_pt, add_zero] at k
  simpa [k, z, coeff, co] using e

theorem IsCuspForm.coeff_le (h : IsCuspForm N f) (z : N ≠ 0) (k : ℕ) : ∃ C ≥ 0, ∀ n, ∀ y > 0, ‖coeff f n y‖ ≤ C / y ^ k :=
  (h.rapid z 1 k).imp fun C b => ⟨b.1, fun n y p => norm_coeff_le (fun x => by simpa only [one_smul, im_pt p] using b.2 (pt x y)) n⟩

namespace IsEigenform
variable (h : IsEigenform N f a) (z : N ≠ 0)
include h z

theorem coeff_mul {n : ℕ} {m : ℤ} (c : n.Coprime m.natAbs) (p : 0 < y) : coeff f (m * n) y = a n / √n * coeff f m (n * y) := by
  obtain rfl | k := n.eq_zero_or_pos
  · simp [h.coeff_zero z]
  have e := h.isPeriodic.coeff_hecke_coprime N k.ne' c (y := n * y) (by positivity)
  rw [h.eigen n k, coeff_smul, mul_div_cancel_left₀ _ (by positivity)] at e
  rw [div_mul_eq_mul_div, e, mul_div_cancel_left₀]; simpa using k.ne'

theorem coeff_unit (ε : ℤˣ) (n : ℕ) (p : 0 < y) : coeff f (ε * n) y = a n / √n * coeff f ε (n * y) := h.coeff_mul z (by simp) p

theorem exists_unit : ∃ ε : ℤˣ, ∃ y > 0, coeff f ε y ≠ 0 := by
  by_contra! k
  refine h.ne_zero (h.isPeriodic.eq_zero fun m y p => ?_)
  have e (ε : ℤˣ) (n : ℕ) : coeff f (ε * n) y = 0 := by
    rw [h.coeff_unit z ε n p]
    obtain rfl | o := n.eq_zero_or_pos
    exacts [by simp, by rw [k _ _ (by positivity), mul_zero]]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  exacts [by simpa using e 1 n, by simpa using e (-1) n]

theorem norm_le : ∃ C, ∀ n : ℕ, ‖a n / √n‖ ≤ C := by
  obtain ⟨ε, y, p, w⟩ := h.exists_unit z
  obtain ⟨C, c, b⟩ := h.coeff_le z 0
  refine ⟨C / ‖coeff f ε y‖, fun n => (le_div_iff₀ (by positivity)).2 ?_⟩
  obtain rfl | o := n.eq_zero_or_pos
  · simpa
  have e := b (ε * n) (y / n) (by positivity)
  rwa [h.coeff_unit z _ _ (by positivity), mul_div_cancel₀ _ (by positivity), norm_mul, pow_zero, div_one] at e

end IsEigenform
end Maass.Statement
