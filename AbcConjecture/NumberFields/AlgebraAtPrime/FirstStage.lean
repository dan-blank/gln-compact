import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

namespace FlatProd

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem deg_eq_sum_support (ω : ι → ℝ) (a : Mon dep) :
    deg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * dv p v) := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section mem_dLe_of_flat_degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem mem_dLe_of_flat_degrees {Q : O K (depOne r m)} (ω : FieldLetter r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.a0}) A) (h2 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.b0}) A)
    (h3 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.al}) B) (h4 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.be}) B)
    (h5 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) 0) :
    Q ∈ weightedDegreeLE p (depOne r m) K ω (ω FieldLetter.a0 * A + ω FieldLetter.b0 * A + ω FieldLetter.al * B + ω FieldLetter.be * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω FieldLetter.a0 * towerIndicator {FieldLetter.a0} x + ω FieldLetter.b0 * towerIndicator {FieldLetter.b0} x + ω FieldLetter.al * towerIndicator {FieldLetter.al} x +
      ω FieldLetter.be * towerIndicator {FieldLetter.be} x + (∑ y, ω y) * towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω FieldLetter.a0) (PowerLocus.zero_le_towerIndicator {FieldLetter.a0} x)
    have n2 := mul_nonneg (hω FieldLetter.b0) (PowerLocus.zero_le_towerIndicator {FieldLetter.b0} x)
    have n3 := mul_nonneg (hω FieldLetter.al) (PowerLocus.zero_le_towerIndicator {FieldLetter.al} x)
    have n4 := mul_nonneg (hω FieldLetter.be) (PowerLocus.zero_le_towerIndicator {FieldLetter.be} x)
    have n5 := mul_nonneg hS (PowerLocus.zero_le_towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x)
    by_cases hx : x ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be} : Finset (FieldLetter r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : towerIndicator {FieldLetter.a0} (FieldLetter.a0 : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n1 ⊢; linarith
      · have : towerIndicator {FieldLetter.b0} (FieldLetter.b0 : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n2 ⊢; linarith
      · have : towerIndicator {FieldLetter.al} (FieldLetter.al : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n3 ⊢; linarith
      · have : towerIndicator {FieldLetter.be} (FieldLetter.be : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n4 ⊢; linarith
    · have : towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x = 1 := by
        show (if x ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ : Finset (FieldLetter r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at n5 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_dLe.2 fun a ha => ?_
  have e : deg p (fun x => ω FieldLetter.a0 * towerIndicator {FieldLetter.a0} x + ω FieldLetter.b0 * towerIndicator {FieldLetter.b0} x + ω FieldLetter.al * towerIndicator {FieldLetter.al} x +
      ω FieldLetter.be * towerIndicator {FieldLetter.be} x + (∑ y, ω y) * towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x) a =
      ω FieldLetter.a0 * deg p (towerIndicator {FieldLetter.a0}) a + ω FieldLetter.b0 * deg p (towerIndicator {FieldLetter.b0}) a + ω FieldLetter.al * deg p (towerIndicator {FieldLetter.al}) a +
      ω FieldLetter.be * deg p (towerIndicator {FieldLetter.be}) a + (∑ y, ω y) * deg p (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) a := by
    simp only [deg_eq_sum_support, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1 := mul_le_mul_of_nonneg_left (mem_dLe.1 h1 a ha) (hω FieldLetter.a0)
  have k2 := mul_le_mul_of_nonneg_left (mem_dLe.1 h2 a ha) (hω FieldLetter.b0)
  have k3 := mul_le_mul_of_nonneg_left (mem_dLe.1 h3 a ha) (hω FieldLetter.al)
  have k4 := mul_le_mul_of_nonneg_left (mem_dLe.1 h4 a ha) (hω FieldLetter.be)
  have k5 := mul_le_mul_of_nonneg_left (mem_dLe.1 h5 a ha) hS
  have := deg_mono (p := p) hle a
  rw [e] at this
  linarith

end mem_dLe_of_flat_degrees

end FlatProd

end AbcNumberFields.A
