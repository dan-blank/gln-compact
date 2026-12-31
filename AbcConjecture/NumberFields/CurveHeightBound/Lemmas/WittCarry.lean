import AbcConjecture.NumberFields.CurveHeightBound.WittAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open MvPolynomial

section Carry
variable (p : ℕ) [hp : Fact p.Prime]

theorem natCast_prime_ne_zero (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

theorem p_mul_wittMul_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem wittMul_one_eq :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (natCast_prime_ne_zero p _) (p_mul_wittMul_one p)

theorem coeff_one_mul {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, wittMul_one_eq]
  simp [WittVector.peval, Function.uncurry]

end Carry

section Shape
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {a : ℕ}

def WittShape (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map wittReduction f).IsWeightedHomogeneous (w3 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w3 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) f).coeff 0 = lv0 K (MvPolynomial.map wittReduction f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (u3 p K) f).coeff 1 =
      ∑ j, lv0 K (MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p) * MvPolynomial.X (j, 1) + lv0 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittReduction f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittReduction f)

theorem wittShape_C (c : WittVector p K) : WittShape p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, lv0, rename_C]
    rfl
  · simp [lv0, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem WittShape.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittShape p K a e₁ g)
    (hh : WittShape p K a e₂ h) : WittShape p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hC1, hg1, hg2, hg3⟩ := hg
  obtain ⟨hh0, C2, hC2, hh1, hh2, hh3⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul hh0,
    MvPolynomial.map wittReduction g ^ p * C2 + MvPolynomial.map wittReduction h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have k1 := (hg0.pow p).mul hC2
    have k2 := (hh0.pow p).mul hC1
    have w1 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w2 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w1] at k1
    rw [w2] at k2
    exact k1.add k2
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hh1, map_mul, map_mul]
  · rw [eval₂_mul, coeff_one_mul, hg1, hh1, hg2, hh2]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map wittReduction)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hh3, mul_zero, add_zero]
    rw [add_pow_char]
    have hpow : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [hpow]
    ring

theorem WittShape.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittShape p K a e g) (n : ℕ) :
    WittShape p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using wittShape_C (p := p) (K := K) (a := a) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

end Shape

end AbcNumberFields.D
