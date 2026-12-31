import GaussianModel.QuaternionForms.ModularCurves.CuspForms.HeckeOnCoefficients
import GaussianModel.QuaternionForms.Cone.WeightTwoForms.Defs

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter Function Complex
open UpperHalfPlane hiding I
open scoped Real

variable {N q : ℕ} {f : ℍ → ℂ} {a c : ℕ → ℂ}

def EigenSeq (N : ℕ) (a c : ℕ → ℂ) : Prop := c 0 = 0 ∧ ∀ q, q.Prime → ∀ n, heckeSeq N q c n = a q * c n

theorem EigenSeq.mul (h : EigenSeq N a c) {n : ℕ} {u : ℂ} (hu : c n = c 1 * u) (m : ℕ) (hm : m.Coprime n) : c (m * n) = c m * u := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  rcases eq_or_ne m 1 with rfl | h1
  · simpa
  obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd h1
  rcases k.eq_zero_or_pos with rfl | h0
  · simp [h.1]
  have lt : k < q * k := lt_mul_left h0 hq.one_lt
  have e1 := h.2 q hq (k * n)
  have e2 := h.2 q hq k
  simp only [heckeSeq, hm.coprime_mul_right.dvd_mul_right, ih k lt hm.coprime_mul_left, ← mul_assoc] at e1 e2
  by_cases d : q ∣ k
  · rw [Nat.mul_div_right_comm d, ih _ ((k.div_le_self q).trans_lt lt) (hm.coprime_mul_left.coprime_div_left d)] at e1
    rw [ite_eq_left d] at e1 e2
    linear_combination e1 - u * e2
  · rw [ite_eq_right d] at e1 e2
    linear_combination e1 - u * e2

theorem EigenSeq.factor (h : EigenSeq N a c) (h1 : c 1 = 1) (hq : q.Prime) {x S : ℂ} (hS : HasSum (fun k => c (q ^ k) * x ^ k) S) :
    S = (1 - a q * x + (if q ∣ N then 0 else q : ℂ) * x ^ 2)⁻¹ := by
  have e : c q = a q := by simpa [heckeSeq, hq.ne_one, h1] using h.2 q hq 1
  have r (k : ℕ) := h.2 q hq (q * q ^ k)
  simp only [heckeSeq, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hq.pos] at r
  generalize (if q ∣ N then 0 else q : ℂ) = y at r
  have := (((hasSum_nat_add_iff' 2).2 hS).add (hS.mul_left (y * x ^ 2))).unique
    ((((hasSum_nat_add_iff' 1).2 hS).mul_left (a q * x)).congr_fun fun k => by simp only [pow_succ' q]; linear_combination x ^ (k + 2) * r k)
  simp [Finset.sum_range_succ, h1, e] at this
  exact eq_inv_of_mul_eq_one_left (by linear_combination this)

theorem EigenSeq.hasProd (h : EigenSeq N a c) (h1 : c 1 = 1) {s L : ℂ} (hL : HasSum (fun n => c n * (n : ℂ) ^ (-s)) L) :
    HasProd (fun q : Nat.Primes => (1 - a q * (q : ℂ) ^ (-s) + if q.1 ∣ N then 0 else (q : ℂ) ^ (1 - 2 * s))⁻¹) L := by
  rw [← hL.tsum_eq]
  refine (EulerProduct.eulerProduct_hasProd (f := fun n => c n * (n : ℂ) ^ (-s)) (by simp [h1]) (fun {m n} k => ?_)
    hL.summable.norm (by simp [h.1])).congr_fun fun q => ?_
  · rw [h.mul (u := c n) (by simp [h1]) m k, Nat.cast_mul, natCast_mul_natCast_cpow]; ring
  have e (k : ℕ) : ((q.1 ^ k : ℕ) : ℂ) ^ (-s) = ((q : ℂ) ^ (-s)) ^ k := by rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  have := hL.summable.comp_injective (Nat.pow_right_injective q.2.two_le)
  simp only [comp_def, e] at this ⊢
  rw [h.factor h1 q.2 this.hasSum, sub_eq_add_neg 1 (2 * s), cpow_add _ _ (mod_cast q.2.ne_zero), ← mul_neg, cpow_ofNat_mul]
  simp

end QuaternionForms.Modular.Forms
