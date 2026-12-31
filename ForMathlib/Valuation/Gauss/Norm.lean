import ForMathlib.Valuation.Extension.Basic
later_mathlib

namespace Valuation

variable {R σ Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]

section MonoidAlgebra

open AddMonoidAlgebra Finset

variable {M : Type*} [AddCommMonoid M] (u : Valuation R Γ) (χ : AddChar M Γ)

theorem isGreatest_sup_weighted_coeff (P : R[M]) :
    IsGreatest (Set.range fun d ↦ u (P.coeff d) * χ d)
    (P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d) := by
  refine ⟨?_, Set.forall_mem_range.2 fun d ↦ ?_⟩
  · obtain rfl | ne := eq_or_ne P 0
    · exact ⟨0, by simp [bot_eq_zero]⟩
    have nonempty : P.coeff.support.Nonempty := by simpa
    obtain ⟨d, -, sup_eq⟩ := exists_mem_eq_sup _ nonempty fun d ↦ u (P.coeff d) * χ d
    exact ⟨d, sup_eq.symm⟩
  · by_cases zero : P.coeff d = 0
    · simp [zero]
    · exact le_sup (f := fun d ↦ u (P.coeff d) * χ d) (Finsupp.mem_support_iff.2 zero)

variable [UniqueSums M]

theorem isGreatest_coeff_mul_mul {P Q : R[M]} {p q : Γ}
    (hP : IsGreatest (Set.range fun d ↦ u (P.coeff d) * χ d) p)
    (hQ : IsGreatest (Set.range fun d ↦ u (Q.coeff d) * χ d) q) :
    IsGreatest (Set.range fun d ↦ u ((P * Q).coeff d) * χ d) (p * q) := by
  classical
  let pairs (d : M) := {e ∈ P.coeff.support ×ˢ Q.coeff.support | e.1 + e.2 = d}
  have coeff_eq (d) : (P * Q).coeff d = ∑ e ∈ pairs d, P.coeff e.1 * Q.coeff e.2 := by
    rw [sum_filter, sum_product, coeff_mul]
    rfl
  have product {d e} (he : e ∈ pairs d) :
      u (P.coeff e.1 * Q.coeff e.2) * χ d = u (P.coeff e.1) * χ e.1 *
        (u (Q.coeff e.2) * χ e.2) := by
    rw [← (mem_filter.1 he).2, χ.map_add_eq_mul, map_mul, mul_mul_mul_comm]
  have bound (a b) : u (P.coeff a) * χ a * (u (Q.coeff b) * χ b) ≤ p * q :=
    mul_le_mul' (hP.2 ⟨a, rfl⟩) (hQ.2 ⟨b, rfl⟩)
  have le (d) : u ((P * Q).coeff d) * χ d ≤ p * q :=
    coeff_eq d ▸ sum_induction _ (u · * χ d ≤ p * q)
      (fun x y hx hy ↦ by grw [u.map_add, ← max_mul_mul_right, max_le hx hy]) (by simp)
      fun e he ↦ (product he).trans_le (bound ..)
  refine ⟨?_, Set.forall_mem_range.2 le⟩
  obtain zero | ne := eq_or_ne (p * q) 0
  · exact ⟨0, (le 0).antisymm (by simp [zero])⟩
  have largest {F : R[M]} {r : Γ} (ne : r ≠ 0) (hF : r ∈ Set.range fun d ↦ u (F.coeff d) * χ d) :
      {d ∈ F.coeff.support | u (F.coeff d) * χ d = r}.Nonempty :=
    hF.imp fun d eq ↦ mem_filter.2
      ⟨Finsupp.mem_support_iff.2 fun zero ↦ ne (by simp [← eq, zero]), eq⟩
  obtain ⟨a, ha, b, hb, unique⟩ := UniqueSums.uniqueAdd_of_nonempty
    (largest (left_ne_zero_of_mul ne) hP.1) (largest (right_ne_zero_of_mul ne) hQ.1)
  simp only [UniqueAdd, mem_filter] at ha hb unique
  have hab : (a, b) ∈ pairs (a + b) := mem_filter.2 ⟨mk_mem_product ha.1 hb.1, rfl⟩
  have others_lt (e) (he : e ∈ pairs (a + b) \ {(a, b)}) :
      u (P.coeff e.1 * Q.coeff e.2) < u (P.coeff a * Q.coeff b) := by
    obtain ⟨he, other⟩ := mem_sdiff.1 he
    refine lt_of_mul_lt_mul_right (a := χ (a + b)) ?_ zero_le
    rw [product he, product hab, ha.2, hb.2]
    refine (bound ..).lt_of_ne fun eq ↦ other ?_
    obtain ⟨eq_p, eq_q⟩ := (mul_eq_mul_iff_eq_and_eq_of_pos (hP.2 ⟨_, rfl⟩) (hQ.2 ⟨_, rfl⟩)
      (zero_lt_iff.2 (left_ne_zero_of_mul (eq.trans_ne ne)))
      (zero_lt_iff.2 (right_ne_zero_of_mul ne))).1 eq
    grind
  exact ⟨a + b, by simp only [coeff_eq, u.map_sum_eq_of_lt hab others_lt, product hab, ha.2, hb.2]⟩

noncomputable def monoidGauss : Valuation R[M] Γ :=
  have greatest := u.isGreatest_sup_weighted_coeff χ
  { toFun P := P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d
    map_zero' := by simp [bot_eq_zero]
    map_one' := by
      have : Nontrivial R := domain_nontrivial u u.map_zero u.map_one
      simp [one_def]
    map_mul' P Q := (greatest _).unique (u.isGreatest_coeff_mul_mul χ (greatest P) (greatest Q))
    map_add_le_max' P Q := Finset.sup_le fun d _ ↦ by
      grw [coeff_add, Finsupp.add_apply, u.map_add, ← max_mul_mul_right]
      exact max_le_max ((greatest P).2 ⟨d, rfl⟩) ((greatest Q).2 ⟨d, rfl⟩) }

theorem monoidGauss_single (d : M) (a : R) : u.monoidGauss χ (single d a) = u a * χ d := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  · change (Finsupp.single d a).support.sup _ = _
    simp [ne]

theorem supp_monoidGauss {K : Type*} [Field K] (u : Valuation K Γ) {χ : AddChar M Γ}
    (hχ : ∀ d, χ d ≠ 0) : (u.monoidGauss χ).supp = ⊥ := by
  refine eq_bot_iff.2 fun P (zero : _ = _) ↦ AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
  simpa [hχ] using ((u.isGreatest_sup_weighted_coeff χ P).2 ⟨d, rfl⟩).trans_eq zero

end MonoidAlgebra

section MvPolynomial

open MvPolynomial Finset

variable (u : Valuation R Γ) (w : σ → Γ)

noncomputable def weightedGauss : Valuation (MvPolynomial σ R) Γ :=
  u.monoidGauss ⟨fun d ↦ d.prod fun i (n : ℕ) ↦ w i ^ n, rfl,
    fun _ _ ↦ Finsupp.prod_add_index' (by simp) (by simp [pow_add])⟩

theorem isGreatest_weightedGauss (P : MvPolynomial σ R) : IsGreatest
    (.range fun d ↦ u (P.coeff d) * d.prod fun i (n : ℕ) ↦ w i ^ n) (u.weightedGauss w P) :=
  (u.isGreatest_sup_weighted_coeff _ P : IsGreatest _ (u.weightedGauss w P))

@[simp]
theorem weightedGauss_monomial (d : σ →₀ ℕ) (a : R) :
    u.weightedGauss w (monomial d a) = u a * d.prod fun i (n : ℕ) ↦ w i ^ n :=
  u.monoidGauss_single ..

@[simp]
theorem weightedGauss_C (a : R) : u.weightedGauss w (C a) = u a := by
  simpa using u.weightedGauss_monomial w 0 a

@[simp]
theorem weightedGauss_X (i : σ) : u.weightedGauss w (X i) = w i := by
  simp [X]

theorem supp_weightedGauss {K : Type*} [Field K] (u : Valuation K Γ) {w : σ → Γ}
    (hw : ∀ i, w i ≠ 0) : (u.weightedGauss w).supp = ⊥ :=
  u.supp_monoidGauss (by simp [Finsupp.prod, prod_eq_zero_iff, hw])

noncomputable abbrev gauss : Valuation (MvPolynomial σ R) Γ := u.weightedGauss 1

theorem isGreatest_gauss (P : MvPolynomial σ R) :
    IsGreatest (Set.range fun d ↦ u (P.coeff d)) (u.gauss P) := by
  simpa using u.isGreatest_weightedGauss 1 P

theorem coeff_le_gauss (P : MvPolynomial σ R) (d : σ →₀ ℕ) : u (P.coeff d) ≤ u.gauss P :=
  (u.isGreatest_gauss P).2 ⟨d, rfl⟩

theorem gauss_le_iff {P : MvPolynomial σ R} {γ : Γ} : u.gauss P ≤ γ ↔ ∀ d, u (P.coeff d) ≤ γ :=
  (isLUB_le_iff (u.isGreatest_gauss P).isLUB).trans Set.forall_mem_range

end MvPolynomial

open Polynomial

variable {ρ : Γ} (v : Valuation R Γ) {P F : R[X]} {r : R}

noncomputable def discNorm (ρ : Γ) : Valuation R[X] Γ :=
  (v.monoidGauss ⟨(ρ ^ ·), pow_zero ρ, pow_add ρ⟩).comap (toFinsuppIso R).toRingHom

theorem discNorm_le_iff {γ : Γ} : v.discNorm ρ P ≤ γ ↔ ∀ k : ℕ, v (P.coeff k) * ρ ^ k ≤ γ :=
  (isLUB_le_iff (v.isGreatest_sup_weighted_coeff _ P.toFinsupp).isLUB).trans Set.forall_mem_range

theorem mul_pow_le_discNorm (P : R[X]) (k : ℕ) : v (P.coeff k) * ρ ^ k ≤ v.discNorm ρ P :=
  v.discNorm_le_iff.1 le_rfl k

@[simp] theorem discNorm_X : v.discNorm ρ X = ρ :=
  (v.monoidGauss_single _ 1 1).trans (by simp)

end Valuation
