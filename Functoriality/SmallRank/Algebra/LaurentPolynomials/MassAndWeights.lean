import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

theorem HasNonnegCoeffs.add {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (f + g) := fun w => by
  simpa using add_nonneg (hf w) (hg w)

theorem HasNonnegCoeffs.zero : HasNonnegCoeffs (0 : IntLaurentPolynomialRing n) := fun w => by simp

theorem HasNonnegCoeffs.monomial_hasNonnegCoeffs (a : W n) : HasNonnegCoeffs (laurentMonomial₃ a) := fun w => by
  rw [coeff_laurentMonomial]; split_ifs <;> simp

theorem HasNonnegCoeffs.one : HasNonnegCoeffs (1 : IntLaurentPolynomialRing n) := by simpa using HasNonnegCoeffs.monomial_hasNonnegCoeffs (0 : W n)

theorem HasNonnegCoeffs.mul {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (f * g) := fun w => by
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

theorem HasNonnegCoeffs.sum {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (h : ∀ i ∈ s, HasNonnegCoeffs (f i)) :
    HasNonnegCoeffs (∑ i ∈ s, f i) := fun w => by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi w

theorem HasNonnegCoeffs.prod {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (h : ∀ i ∈ s, HasNonnegCoeffs (f i)) :
    HasNonnegCoeffs (∏ i ∈ s, f i) :=
  Finset.prod_induction f HasNonnegCoeffs (fun _ _ => HasNonnegCoeffs.mul) HasNonnegCoeffs.one h

theorem HasNonnegCoeffs.pow {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (k : ℕ) : HasNonnegCoeffs (f ^ k) := by
  induction k with
  | zero => simpa using HasNonnegCoeffs.one
  | succ k ih => simpa [pow_succ] using ih.mul h

theorem HasNonnegCoeffs.act {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (s : Perm (Fin n)) : HasNonnegCoeffs (act s f) := fun w => by
  rw [coeff_act]; exact h _

theorem HasNonnegCoeffs.bar {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) : HasNonnegCoeffs (bar f) := fun w => by
  rw [coeff_bar]; exact h _

def massHom : IntLaurentPolynomialRing n →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (W n) 1).toRingHom

theorem mass_eq (f : IntLaurentPolynomialRing n) : mass f = massHom f := by
  simp [mass, massHom, AddMonoidAlgebra.lift_apply, Finsupp.sum]

@[simp] theorem mass_monomial₂ (w : W n) : mass (laurentMonomial₃ w) = 1 := by
  simp [mass_eq, massHom, laurentMonomial₃, AddMonoidAlgebra.lift_single]

@[simp] theorem mass_add (f g : IntLaurentPolynomialRing n) : mass (f + g) = mass f + mass g := by simp [mass_eq]
@[simp] theorem mass_mul (f g : IntLaurentPolynomialRing n) : mass (f * g) = mass f * mass g := by simp [mass_eq]
@[simp] theorem mass_one : mass (1 : IntLaurentPolynomialRing n) = 1 := by simp [mass_eq]
@[simp] theorem mass_zero : mass (0 : IntLaurentPolynomialRing n) = 0 := by simp [mass_eq]

theorem count_weights_eq_toNat_coeff (f : IntLaurentPolynomialRing n) (w : W n) : (weightMultiset₂ f).count w = (f.coeff w).toNat := by
  unfold weightMultiset₂ Finsupp.sum
  rw [Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hw : w ∈ f.coeff.support
  · rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun h => absurd hw h
  · rw [Finsupp.notMem_support_iff.1 hw, Finset.sum_eq_zero]
    · simp
    · intro b hb
      have : w ≠ b := fun h => hw (h ▸ hb)
      simp [this]

def ms (S : Multiset (W n)) : IntLaurentPolynomialRing n := (S.map laurentMonomial₃).sum

@[simp] theorem monomialSum_zero : ms (0 : Multiset (W n)) = 0 := by simp [ms]
@[simp] theorem monomialSum_cons (a : W n) (S : Multiset (W n)) : ms (a ::ₘ S) = laurentMonomial₃ a + ms S := by simp [ms]
@[simp] theorem monomialSum_add (S S' : Multiset (W n)) : ms (S + S') = ms S + ms S' := by simp [ms]

theorem coeff_monomialSum (S : Multiset (W n)) (w : W n) : (ms S).coeff w = S.count w := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [monomialSum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, coeff_laurentMonomial,
      Multiset.count_cons]
    by_cases h : a = w
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

theorem HasNonnegCoeffs.ms (S : Multiset (W n)) : HasNonnegCoeffs (ms S) := fun w => by rw [coeff_monomialSum]; positivity

theorem weights_monomialSum (S : Multiset (W n)) : weightMultiset₂ (ms S) = S := by
  ext w
  rw [count_weights_eq_toNat_coeff, coeff_monomialSum]
  simp

@[simp] theorem weightMultiset_zero : weightMultiset₂ (0 : IntLaurentPolynomialRing n) = 0 := by
  simpa using weights_monomialSum (0 : Multiset (W n))

@[simp] theorem weights_monomial (a : W n) : weightMultiset₂ (laurentMonomial₃ a) = {a} := by
  have := weights_monomialSum ({a} : Multiset (W n))
  rwa [show ms ({a} : Multiset (W n)) = laurentMonomial₃ a by simp [ms]] at this

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

theorem evalTorus_monomial (t : T n) (w : W n) : ev t (laurentMonomial₃ w) = UnitAddTorus.mFourier w t := by
  simp [ev, laurentMonomial₃, AddMonoidAlgebra.lift_single]

theorem norm_evalTorus_monomial (t : T n) (w : W n) : ‖ev t (laurentMonomial₃ w)‖ = 1 := by
  simp only [evalTorus_monomial, UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

theorem continuous_ev (f : IntLaurentPolynomialRing n) : Continuous fun t : T n => ev t f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simpa using continuous_const
  | hadd f g hf hg => simp only [map_add]; exact hf.add hg
  | hm w c =>
    simp only [map_zsmul, evalTorus_monomial]
    exact (UnitAddTorus.mFourier w).continuous.const_smul c

theorem Del_ne_zero : Del n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_
  exact (Finset.mem_offDiag.1 hp).2.2 (basisWeight_injective (laurentMonomial_injective h))

end SchurFunctorLifts
end
end
