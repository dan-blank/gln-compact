import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.RootOfUnityConjugate
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section A
variable {l : ℕ} [Fact l.Prime]

theorem rootOfUnity_eq_of_norm_sub_lt_one₂ {N : ℕ} (hlN : ¬ l ∣ N) {x y : ℂ_[l]} (hx : x ^ N = 1) (hy : y ^ N = 1) (h : ‖x - y‖ < 1) : x = y := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hlN (dvd_zero l)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hN0] at hy; exact zero_ne_one hy
  have hyn : ‖y‖ = 1 := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root (Nat.pos_of_ne_zero hN0) hy
  have hw1 : ‖x * y⁻¹ - 1‖ < 1 := by
    have e : x * y⁻¹ - 1 = (x - y) * y⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hy0]
    rw [e, norm_mul, norm_inv, hyn, inv_one, mul_one]; exact h
  have hwN : (x * y⁻¹) ^ N = 1 := by rw [mul_pow, inv_pow, hx, hy, inv_one, mul_one]
  by_contra hne
  have hw : x * y⁻¹ ≠ 1 := fun hw => hne ((mul_inv_eq_one₀ hy0).1 hw)
  have hsum : ∑ i ∈ Finset.range N, (x * y⁻¹) ^ i = 0 := by
    have := geom_sum_mul (x * y⁻¹) N
    rw [hwN, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw)
  have hwn : ‖x * y⁻¹‖ ≤ 1 := by
    have e : x * y⁻¹ = (x * y⁻¹ - 1) + 1 := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw1.le (by simp))
  have hclose : ∀ s : Finset ℕ, ‖∑ i ∈ s, ((x * y⁻¹) ^ i - 1)‖ < 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.lt_add ?_ ih
      have := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pw (b := 1) hwn (by simp) hw1 j
      simpa using this
  have hNn : ¬ ‖(N : ℂ_[l])‖ < 1 := by
    intro hlt
    have h1 : ((N : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = (N : ℂ_[l]) := by simp
    have h2 : Ideal.Quotient.mk (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.OpenUnitBallIdeal₅ l) (N : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) = 0 := by rw [PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.res_eq_zero, h1]; exact hlt
    rw [map_natCast] at h2
    exact hlN ((CharP.cast_eq_zero_iff (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.UnitBallResidueField l) l N).1 h2)
  have e : ∑ i ∈ Finset.range N, ((x * y⁻¹) ^ i - 1) = - (N : ℂ_[l]) := by
    rw [Finset.sum_sub_distrib, hsum]; simp
  have hc := hclose (Finset.range N)
  rw [e, norm_neg] at hc
  exact hNn hc
end A

end PadicSections.G.LocalCurveModels
