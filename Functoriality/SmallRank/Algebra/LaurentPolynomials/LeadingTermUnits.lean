import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}
namespace LexLeadingExponent
def D (w : W n) : WithBot (Lex (W n)) := ((toLex w : Lex (W n)) : WithBot (Lex (W n)))

theorem D_inj : Function.Injective (D (n := n)) := fun a b h => by
  simpa [D] using h

end LexLeadingExponent
open LexLeadingExponent

def ld (f : IntLaurentPolynomialRing n) : Lex (W n) := WithBot.unbotD 0 (f.supDegree D)
def lc (f : IntLaurentPolynomialRing n) : ℤ := f.leadingCoeff D

theorem supDegree_eq {f : IntLaurentPolynomialRing n} (h : f ≠ 0) : f.supDegree D = (ld f : WithBot (Lex (W n))) := by
  obtain ⟨a, -, ha⟩ := AddMonoidAlgebra.exists_supDegree_mem_support D h
  simp [ld, ha, D]

theorem lc_eq {f : IntLaurentPolynomialRing n} (h : f ≠ 0) : lc f = f.coeff (ofLex (ld f)) := by
  unfold lc AddMonoidAlgebra.leadingCoeff
  rw [supDegree_eq h]
  congr 1
  exact Function.leftInverse_invFun D_inj (ofLex (ld f))

theorem lc_ne_zero {f : IntLaurentPolynomialRing n} (h : f ≠ 0) : lc f ≠ 0 :=
  (AddMonoidAlgebra.leadingCoeff_ne_zero D_inj).2 h

theorem coeff_leadingExp_ne_zero {f : IntLaurentPolynomialRing n} (h : f ≠ 0) : f.coeff (ofLex (ld f)) ≠ 0 := by
  rw [← lc_eq h]; exact lc_ne_zero h

@[simp] theorem leadingExponent_monomial (w : W n) : ld (laurentMonomial₃ w) = toLex w := by
  have h := coeff_leadingExp_ne_zero (laurentMonomial_ne_zero w)
  rw [coeff_laurentMonomial] at h
  split_ifs at h with hw
  · exact (congrArg toLex hw).symm
  · exact absurd rfl h

@[simp] theorem leadingCoeff_laurent_monomial (w : W n) : lc (laurentMonomial₃ w) = 1 := by
  rw [lc_eq (laurentMonomial_ne_zero w), leadingExponent_monomial]; simp

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}
namespace LaurentMonomialExponents
def ew : (Fin n →₀ ℕ) →+ W n where
  toFun d := fun i => (d i : ℤ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem exponentWeight_injective : Function.Injective (ew (n := n)) := fun a b h => by
  ext i
  have := congrFun h i
  simpa [ew] using this

def one (n : ℕ) : W n := ∑ i, er i

theorem one_apply (j : Fin n) : one n j = 1 := by
  simp [one, er, Finset.sum_apply, Pi.single_apply]

theorem laurent_monomial_sum {ι : Type*} (s : Finset ι) (f : ι → W n) : laurentMonomial₃ (∑ i ∈ s, f i) = ∏ i ∈ s, laurentMonomial₃ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, laurentMonomial_add, ih]

theorem laurent_monomial_nsmul (k : ℕ) (v : W n) : laurentMonomial₃ (k • v) = laurentMonomial₃ v ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

end LaurentMonomialExponents
open LaurentMonomialExponents

def pl : MvPolynomial (Fin n) ℤ →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (ew (n := n))

instance algebra_mvPolynomial_laurent : Algebra (MvPolynomial (Fin n) ℤ) (IntLaurentPolynomialRing n) := (pl (n := n)).toAlgebra

theorem algebraMap_eq : algebraMap (MvPolynomial (Fin n) ℤ) (IntLaurentPolynomialRing n) = pl := rfl

theorem polyToLaurent_injective : Function.Injective (pl (n := n)) :=
  AddMonoidAlgebra.mapDomain_injective exponentWeight_injective

theorem polyToLaurent_monomial (d : Fin n →₀ ℕ) (c : ℤ) : pl (MvPolynomial.monomial d c) = c • laurentMonomial₃ (ew d) := by
  show AddMonoidAlgebra.mapDomain ew (AddMonoidAlgebra.single d c) = _
  rw [AddMonoidAlgebra.mapDomain_single, laurentMonomial₃, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem polyToLaurent_X₂ (i : Fin n) : pl (MvPolynomial.X i) = laurentMonomial₃ (er i) := by
  rw [MvPolynomial.X, polyToLaurent_monomial, one_smul]
  congr 1
  ext j
  simp [ew, er, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem polyToLaurent_prod_X_pow (k : ℕ) : pl ((∏ i, MvPolynomial.X i) ^ k) = laurentMonomial₃ (k • one n) := by
  rw [map_pow, map_prod, laurent_monomial_nsmul, one, laurent_monomial_sum]
  simp [polyToLaurent_X₂]

theorem exists_mul_monomial_eq_polynomial (f : IntLaurentPolynomialRing n) : ∃ (p : MvPolynomial (Fin n) ℤ) (k : ℕ), f * laurentMonomial₃ (k • one n) = pl p := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => exact ⟨0, 0, by simp⟩
  | hadd f g hf hg =>
    obtain ⟨p, k, hp⟩ := hf
    obtain ⟨q, l, hq⟩ := hg
    refine ⟨p * (∏ i, MvPolynomial.X i) ^ l + q * (∏ i, MvPolynomial.X i) ^ k, k + l, ?_⟩
    rw [map_add, map_mul, map_mul, polyToLaurent_prod_X_pow, polyToLaurent_prod_X_pow, ← hp, ← hq, add_smul, laurentMonomial_add]
    ring
  | hm w c =>
    let k : ℕ := ∑ i, (w i).natAbs
    have hk : ∀ i, 0 ≤ w i + k := fun i => by
      have : (w i).natAbs ≤ k := Finset.single_le_sum (f := fun i => (w i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (w i + k).toNat
    have hd : ew d = w + k • one n := by
      ext i
      simp [d, ew, one_apply, Int.toNat_of_nonneg (hk i)]
    refine ⟨MvPolynomial.monomial d c, k, ?_⟩
    rw [polyToLaurent_monomial, hd, laurentMonomial_add, smul_mul_assoc]

instance isLocalization_laurent :
    IsLocalization (Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) (IntLaurentPolynomialRing n) := by
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [algebraMap_eq, polyToLaurent_prod_X_pow]
    exact isUnit_laurentMonomial _
  · intro f
    obtain ⟨p, k, h⟩ := exists_mul_monomial_eq_polynomial f
    exact ⟨(p, ⟨_, k, rfl⟩), by rw [algebraMap_eq, polyToLaurent_prod_X_pow, h]⟩
  · intro x y h
    exact ⟨1, by rw [polyToLaurent_injective h]⟩

instance laurent_uniqueFactorizationMonoid : UniqueFactorizationMonoid (IntLaurentPolynomialRing n) :=
  UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) (IntLaurentPolynomialRing n)

instance isNoetherianRing_laurent : IsNoetherianRing (IntLaurentPolynomialRing n) :=
  IsLocalization.isNoetherianRing
    (Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) (IntLaurentPolynomialRing n) inferInstance

instance isIntegrallyClosed_laurent : IsIntegrallyClosed (IntLaurentPolynomialRing n) := inferInstance

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

def weightSubstHom (i j : Fin n) : W n →+ W n where
  toFun w := w + w i • (er j - er i)
  map_zero' := by simp
  map_add' a b := by ext k; simp [add_smul]; ring

def sb (i j : Fin n) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (weightSubstHom i j)

@[simp] theorem subst_monomial₂ (i j : Fin n) (w : W n) : sb i j (laurentMonomial₃ w) = laurentMonomial₃ (weightSubstHom i j w) := by
  simp [sb, laurentMonomial₃]

end SchurFunctorLifts
end
end
