import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem negBinom_succ (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i * ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem sum_mul_one_add_of_pascal {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem coeff_pow_eq_zero {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem ptNu_inl (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    ptNu (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) = uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) := rfl

theorem ptNu_tT (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    ptNu (ι := ι) (φ := φ) (s := s) p K n tT = 1 + nuH p K n := rfl

theorem ptNu_place (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    ptNu (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      uni p (fun _ : Tw' ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem dehom_X_t0 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    dehom (ι := ι) (φ := φ) (s := s) K n hn (X (t0 n hn)) = 1 := by
  rw [dehom]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem dehom_X_of_ne (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : Var (fun _ : Tw' ι φ s => n))
    (hv : v ≠ t0 n hn) : dehom K n hn (X v) = X v := by
  rw [dehom]
  refine (aeval_X _ _).trans ?_
  exact if_neg hv

theorem coeff_zero_nu_eq_zero (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (nuH (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [nuH]

theorem truncate_inverseSeries_mul_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (kk : ℕ) :
    WittVector.truncate n (bK (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n kk) *
      WittVector.truncate n (1 + nuH (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) n) ^ kk = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (nuH (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) (m + 1)) with hNdef
  have hN : N ^ (m + 1) = 0 := by
    rw [hNdef, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, coeff_pow_eq_zero _ (coeff_zero_nu_eq_zero p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ kk, WittVector.truncate (m + 1) (bK (ι := ι) (φ := φ) (s := s) p (JetTheory.Kb p) (m + 1) kk) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((kk + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro kk
    simp only [bK, map_sum, map_mul, map_intCast, map_pow, hNdef]
  rw [map_add, map_one, ← hNdef]
  induction kk with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ kk ih =>
    rw [hB] at ih ⊢
    have step := sum_mul_one_add_of_pascal N m hN (fun i => (-1 : ℤ) ^ i * ((kk + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((kk + i - 1).choose i : ℤ)) (by simp) (fun i => negBinom_succ kk i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ kk), ← mul_assoc, step, ih]

end

end AbcNumberFields.E.Homog
