import ZilberPink.Siegel.AuxiliaryFunction.Statement

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open MvPolynomial SiegelZilberPink.ScaleAuxiliaryFunction

section
variable {τ : Type} {f g : MvPolynomial τ ℤ} {D D' Y Y' : ℕ}
def PolynomialSizeBound (f : MvPolynomial τ ℤ) (D Y : ℕ) : Prop := PS f D (2 ^ Y)
lemma PolynomialSizeBound.mono (h : PolynomialSizeBound f D Y) (h1 : D ≤ D') (h2 : Y ≤ Y') : PolynomialSizeBound f D' Y' :=
  PS.mono h h1 (pow_le_pow_right₀ (by norm_num) h2)
lemma PolynomialSizeBound.mul (h : PolynomialSizeBound f D Y) (h' : PolynomialSizeBound g D' Y') : PolynomialSizeBound (f * g) (D + D') (Y + Y') := by
  rw [PolynomialSizeBound, pow_add]; exact PS.mul h h'
lemma PolynomialSizeBound.sub (h : PolynomialSizeBound f D Y) (h' : PolynomialSizeBound g D Y) : PolynomialSizeBound (f - g) D (Y + 1) := by
  rw [PolynomialSizeBound, pow_succ, mul_two]; exact PS.sub h h'
lemma PolynomialSizeBound.der (H : P3) (h : PolynomialSizeBound f D Y) (i : τ) : PolynomialSizeBound (pderiv i f) D (D + Y) := by
  rw [PolynomialSizeBound, pow_add]; exact (H τ f D _ i).1 h
lemma PolynomialSizeBound.var (i : τ) : PolynomialSizeBound (X i : MvPolynomial τ ℤ) 1 0 := by simpa [PolynomialSizeBound] using PS.X i
lemma PolynomialSizeBound.nat {n : ℕ} (h : n ≤ Y) : PolynomialSizeBound (C (n : ℤ) : MvPolynomial τ ℤ) 0 Y := (PS.C _).mono le_rfl (by
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast h.trans Nat.lt_two_pow_self.le)
lemma PolynomialSizeBound.pow (i : τ) (k : ℕ) : PolynomialSizeBound (X i ^ k : MvPolynomial τ ℤ) k 0 := by simpa [PolynomialSizeBound] using (PS.X i).pow k

def AuxiliaryPolynomial₂ (a b : τ) (P g : MvPolynomial τ ℤ) : MvPolynomial τ ℤ :=
  pderiv a P * (X b * pderiv b g) - X b * pderiv b P * pderiv a g
def DerivationStepPolynomial (a b : τ) (P : MvPolynomial τ ℤ) (m e k : ℕ) (g : MvPolynomial τ ℤ) : MvPolynomial τ ℤ :=
  C (e : ℤ) * (pderiv a P * AuxiliaryPolynomial₂ a b P g - C (m : ℤ) * AuxiliaryPolynomial₂ a b P (pderiv a P) * g) -
    C (k : ℤ) * (pderiv a P * pderiv a P * g)
lemma PolynomialSizeBound.th (H : P3) (a b : τ) {P : MvPolynomial τ ℤ} {s : ℕ} (hP : PolynomialSizeBound P s s) (h : PolynomialSizeBound g D Y) :
    PolynomialSizeBound (AuxiliaryPolynomial₂ a b P g) (s + 1 + D) (2 * s + D + Y + 1) :=
  (((hP.der H a).mul ((PolynomialSizeBound.var b).mul (h.der H b))).mono (by omega) (by omega)).sub
    ((((PolynomialSizeBound.var b).mul (hP.der H b)).mul (h.der H a)).mono (by omega) (by omega))
lemma PolynomialSizeBound.st (H : P3) (a b : τ) {P : MvPolynomial τ ℤ} {s m e k : ℕ} (hP : PolynomialSizeBound P s s) (s1 : 1 ≤ s) (hm : m ≤ 2 * s)
    (he : e ≤ s) (hk : k ≤ s) (h : PolynomialSizeBound g D Y) : PolynomialSizeBound (DerivationStepPolynomial a b P m e k g) (D + 3 * s) (Y + D + 11 * s) := by
  have d := hP.der H a
  have h1 : PolynomialSizeBound (pderiv a P * AuxiliaryPolynomial₂ a b P g - C (m : ℤ) * AuxiliaryPolynomial₂ a b P (pderiv a P) * g) (D + 3 * s) (7 * s + D + Y + 1 + 1) :=
    ((d.mul (PolynomialSizeBound.th H a b hP h)).mono (by omega) (by omega)).sub
      ((((PolynomialSizeBound.nat hm).mul (PolynomialSizeBound.th H a b hP d)).mul h).mono (by omega) (by omega))
  have h2 : PolynomialSizeBound (DerivationStepPolynomial a b P m e k g) (D + 3 * s) (8 * s + D + Y + 2 + 1) :=
    (((PolynomialSizeBound.nat he).mul h1).mono (by omega) (by omega)).sub
      (((PolynomialSizeBound.nat hk).mul ((d.mul d).mul h)).mono (by omega) (by omega))
  exact h2.mono le_rfl (by omega)

variable {L : Type} [Field L] (δ : Derivation ℤ L L) (x : τ → L) {a b : τ}
lemma chain (hab : a ≠ b) (hb : δ (x b) = x b) (h0 : ∀ i, i ≠ a → i ≠ b → δ (x i) = 0) (g : MvPolynomial τ ℤ) :
    δ (aeval x g) = aeval x (pderiv a g) * δ (x a) + x b * aeval x (pderiv b g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C n => rw [algHom_C, Derivation.map_algebraMap, pderiv_C, pderiv_C]; simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp]
    by_cases h1 : i = a
    · subst h1
      rw [pderiv_X_self, pderiv_X_of_ne hab, map_one, map_zero]; ring
    · by_cases h2 : i = b
      · subst h2
        rw [pderiv_X_self, pderiv_X_of_ne h1, map_one, map_zero, hb]; ring
      · rw [pderiv_X_of_ne h1, pderiv_X_of_ne h2, map_zero, h0 i h1 h2]; ring
lemma step (hab : a ≠ b) (hb : δ (x b) = x b) (h0 : ∀ i, i ≠ a → i ≠ b → δ (x i) = 0) {P : MvPolynomial τ ℤ}
    (hP : aeval x P = 0) (m e k : ℕ) {y : L} (hy : aeval x (pderiv a P) ^ m * y = aeval x g) :
    aeval x (pderiv a P) ^ (m + 2) * (e * δ y - k * y) = aeval x (DerivationStepPolynomial a b P m e k g) := by
  have c := chain δ x hab hb h0
  have c0 := c P
  rw [hP, map_zero] at c0
  have th : ∀ g, aeval x (AuxiliaryPolynomial₂ a b P g) = aeval x (pderiv a P) * δ (aeval x g) := fun g => by
    simp only [AuxiliaryPolynomial₂, map_sub, map_mul, aeval_X, c g]
    linear_combination (aeval x (pderiv a g)) * c0
  simp only [DerivationStepPolynomial, map_sub, map_mul, th, algHom_C, map_natCast]
  generalize aeval x (pderiv a P) = d at hy ⊢
  have pw : d * δ (d ^ m) = m * d ^ m * δ d := by
    clear hy
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; linear_combination d * ih
  rw [← hy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (-(e : L) * d * y) * pw
end

def PolynomialToOptionMvPolynomial {σ : Type} : Polynomial (MvPolynomial σ ℤ) →+* MvPolynomial (Option σ) ℤ :=
  Polynomial.eval₂RingHom (rename some : MvPolynomial σ ℤ →ₐ[ℤ] _).toRingHom (X none)
lemma ph_monomial₂ {σ : Type} (n : ℕ) (f : MvPolynomial σ ℤ) : PolynomialToOptionMvPolynomial (Polynomial.monomial n f) = rename some f * X none ^ n := by
  simp [PolynomialToOptionMvPolynomial]
lemma pderiv_none_ph {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) : pderiv none (PolynomialToOptionMvPolynomial p) = PolynomialToOptionMvPolynomial (Polynomial.derivative p) := by
  classical
  have z : ∀ f : MvPolynomial σ ℤ, pderiv none (rename some f) = 0 := fun f => by
    induction f using MvPolynomial.induction_on with
    | C n => rw [rename_C, pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X_of_ne (by simp), smul_zero, smul_zero, add_zero]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n f =>
    rw [Polynomial.derivative_monomial, ph_monomial₂, ph_monomial₂, Derivation.leibniz, z, Derivation.leibniz_pow, pderiv_X_self]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]; ring
lemma aeval_ph {σ L : Type} [Field L] (T : σ → L) (u : L) (p : Polynomial (MvPolynomial σ ℤ)) :
    aeval (fun o : Option σ => o.elim u T) (PolynomialToOptionMvPolynomial p) = (p.map (intPolyEval T)).eval u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n f =>
    rw [ph_monomial₂, Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow, aeval_X, aeval_rename]; rfl

end SiegelZilberPink.ThetaNullArithmetic
