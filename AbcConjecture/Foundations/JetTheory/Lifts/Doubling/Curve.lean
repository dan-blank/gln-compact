module

public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.OnePrime

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem fiberHeightError_le {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l) (hR : (R : ℝ) ≤ l) :
    twistedFiberError C k R k ≤ 4 * C * l ^ 6 := by
  have h₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₂ : Real.log (2 * k * R) ≤ 2 * l * l := (Real.log_le_self (by positivity)).trans (by gcongr)
  have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  calc twistedFiberError C k R k ≤ C * l ^ 3 * l ^ 2 * (2 * l) + C * (l * l) ^ 2 * (2 * l * l) := by unfold twistedFiberError; gcongr
    _ = 4 * C * l ^ 6 := by ring

theorem off_rat {k : ℕ} (E : Arith.IntegerNodeData A k) (hg : ∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.Off (qq (Q, 1)) :=
  off_of_ne E.toData (fun v => by rw [E.cast, hg]) fun v => by
    have : (0 : ℚ) < Q := by exact_mod_cast hQ
    push_cast
    positivity

theorem height_fib_exact (hA : HeightLaws d C) {k : ℕ} (E : Arith.IntegerNodeData A k) {R Q : ℕ} (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R)
    (hg : ∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) : d.D (E.fib (qq (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.fib (qq (Q, 1))).ctr * (∑ v, nrm (E.z v).ctr - nrm (E.fib (qq (Q, 1))).ctr)) +
      (k + 1) * twistedFiberError C k R E.H := by
  obtain ⟨main, gains, -⟩ := hA.twistedFiber E R (Q, 1) (.triv A) hR isCoprime_one_right (off_rat E hg hQ)
    (by simp [Arith.Twist.triv])
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ht ((Q : ℤ), 1) = Real.log Q := by simp [ht, hQ]
  have prox : ∑ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v (Q, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => max_eq_right (sub_nonpos.2 (e ▸ Real.log_le_log hQ' (le_trans
      (by simp [Arith.IntegerNodeData.u, hg]) (le_abs_self _))))
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => gains v
  rw [prox] at main
  simp only [d.Dnu_triv, e] at main sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at sum
  linarith

def zData {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.Fin' (z v)) (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R) :
    Arith.IntegerNodeData A k where
  toData := nodeData (fun v w h => by simpa [node, Fin.ext_iff] using h) z R hz
  gz v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include h₀

include hA
end AbcFoundations.JetTheory.Double
