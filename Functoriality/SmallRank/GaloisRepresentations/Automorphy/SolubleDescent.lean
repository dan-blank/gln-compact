import Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n : ℕ}
theorem IsAutomorphicTotallyReal.iso {l : ℕ} [Fact l.Prime] {k : Fld} {e} {ι : Ql l ≃+* ℂ} {R R' : Rep n (Ql l)} (h : IsAutomorphicTotallyReal k e ι R)
    (i : Iso (Gal k) R R') : IsAutomorphicTotallyReal k e ι R' := h.imp fun _ h => ⟨h.1, h.2.1, i.symm.trans h.2.2⟩
theorem dens_univ (h : WeilDeligneTheory.Cheb) : HasDirichletDensityOne Set.univ := by
  have := nf ⊥
  let e : 𝓞 (⊥ : Fld) ≃+* 𝓞 ℚ := RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ Qb).toRingEquiv
  have := fin_quot (k := ⊥) (L := ⊥)
  refine den_equiv e.symm _ (den_univ (h ⊥ ⊥ inferInstance ⟨le_rfl, fun g _ _ _ => Gal_bot _⟩ Set.univ
    fun _ _ _ => trivial) ?_)
  rw [Set.ncard_univ]
  exact div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n n' : ℕ}
theorem psum_inj {M M' : Multiset ℂ} (h : ∀ k : ℕ, (M.map (· ^ k)).sum = (M'.map (· ^ k)).sum) : M = M' := by
  have p : ∀ p : Polynomial ℂ, (M.map p.eval).sum = (M'.map p.eval).sum := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [Polynomial.eval_add, Multiset.sum_map_add, a, b]
    | monomial k c => simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left, h]
  ext a
  let q : Polynomial ℂ := ∏ b ∈ (M + M').toFinset.erase a, (Polynomial.X - Polynomial.C b)
  have e : ∀ N : Multiset ℂ, N ≤ M + M' → (N.map q.eval).sum = N.count a * q.eval a := fun N le => by
    rw [Finset.sum_multiset_map_count, Finset.sum_eq_single a, nsmul_eq_mul]
    · intro b hb ne
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨ne, Multiset.mem_toFinset.2
        (Multiset.mem_of_le le (Multiset.mem_toFinset.1 hb))⟩) (by simp), smul_zero]
    · intro h; rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 h), zero_smul]
  have q0 : q.eval a ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun b hb => by simpa [sub_eq_zero] using (Finset.mem_erase.1 hb).1.symm
  have := p q
  rw [e _ le_self_add, e _ le_add_self] at this
  exact_mod_cast mul_right_cancel₀ q0 this
theorem charpoly_eq_polyOf_roots (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly = polyOf A.charpoly.roots :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree).symm
theorem tr_pow (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, GaloisRepresentationBasics.charpoly_pow₂ (charpoly_eq_polyOf_roots A) k, GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]
abbrev kr {A : Type} [CommRing A] (a : Matrix (Fin n) (Fin n) A) (b : Matrix (Fin n') (Fin n') A) :
    Matrix (Fin (n * n')) (Fin (n * n')) A :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) a b)
theorem kroneckerFin_mul {A : Type} [CommRing A] (a a' : Matrix (Fin n) (Fin n) A) (b b' : Matrix (Fin n') (Fin n') A) :
    kr (a * a') (b * b') = kr a b * kr a' b' := by
  simp only [Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
theorem roots_fix {σ : ℂ ≃+* ℂ} {q : Polynomial ℂ} (h : ∀ i, σ (q.coeff i) = q.coeff i) : q.roots.map σ = q.roots := by
  have e1 : q.map σ.toRingHom = q := Polynomial.ext fun i => by simp [h]
  conv_rhs => rw [← e1]
  exact Polynomial.roots_map_of_injective_of_card_eq_natDegree σ.toRingHom.injective
    IsAlgClosed.card_roots_eq_natDegree
end AutomorphicRepresentationsGL
end
end
