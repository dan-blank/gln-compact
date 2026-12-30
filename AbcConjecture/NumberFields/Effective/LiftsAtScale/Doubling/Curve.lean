module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.OnePrime
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Basic
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Curve

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.AbcNumberFields.LiftsT.height_fib (hA : HeightLaws d C) (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {k : ℕ} (E : Arith.IntegerNodeData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.gz v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.fib (qq (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (nrm (E.fib (qq (Q, 1))).ctr * (∑ v, nrm (E.z v).ctr - nrm (E.fib (qq (Q, 1))).ctr)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_lam_ge (8 * C) (AbcNumberFields.LiftsT.T_8 C),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (height_fib_exact hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ twistedFiberError C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold twistedFiberError
    positivity
  calc (k + 1) * twistedFiberError C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact fiberHeightError_le hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.AbcNumberFields.LiftsT.most_not_dvd (C₁ : ℝ)
    [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    Most (s.ti 1) fun p : PrimeWindow₂ C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_pow_nine_le_primeCount_atScale h₀,
    AbcNumberFields.LiftsT.ev_J_ge (2 * C₁ + 2) (AbcNumberFields.LiftsT.T_22 C₁),
    AbcNumberFields.LiftsT.ev_J 1 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_pos] with s hn hC h2 ⟨ht, htl, hlJ⟩ k Q hQ hk hlog
  have hl : 0 < s.lam := by linarith
  have hJ : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, Most (s.ti 2) fun p : PrimeWindow₂ C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine Most.not_dvd (by omega) ?_
    have hv : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hlJ)
    have hv0 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.ti 2 * s.J ^ 9 := by
      rw [Sc.ti, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJ (by norm_num)
    have h₃ : 0 ≤ s.ti 2 := by unfold Sc.ti; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.ti 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (Most.forall_fin one).mono ?_ fun _ h => h
  calc k * s.ti 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.ti; gcongr
    _ = s.ti 1 := by unfold Sc.ti; field_simp
include hA
end AbcFoundations.JetTheory.Double
