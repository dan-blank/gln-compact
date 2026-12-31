import ForMathlib.Elimination.Ideal.Cramer
import ForMathlib.Elimination.Specialization.ValuedFieldTransfer
later_mathlib

open MvPolynomial Set

variable {K K' τ : Type*} [Field K] [Field K']

theorem MvPolynomial.range_coeff_subset_aeval_X_pow {R : Type*} [CommSemiring R] {n N : ℕ}
    (e : τ ≃ Fin n) {P : MvPolynomial τ R} (lt : P.totalDegree < N) :
    range P.coeff ⊆ range (aeval (fun i ↦ .X ^ N ^ (e i : ℕ)) P : Polynomial R).coeff := by
  have := Fintype.ofEquiv _ e.symm
  let f (m : τ →₀ ℕ) := ∑ i, m i * N ^ (e i : ℕ)
  have image : aeval (fun i ↦ .X ^ N ^ (e i : ℕ)) P =
      ∑ m ∈ P.support, Polynomial.monomial (f m) (P.coeff m) := by
    simp [aeval_def, eval₂_eq', ← pow_mul', Finset.prod_pow_eq_pow_sum, f,
      Polynomial.C_mul_X_pow_eq_monomial]
  let digits (m : P.support) (j : Fin n) : Fin N :=
    ⟨m.1 (e.symm j), ((m.1.le_degree _).trans (le_totalDegree m.2)).trans_lt lt⟩
  have number (m) : finFunctionFinEquiv (digits m) = f m := by simp [digits, f, ← e.sum_comp]
  have injective : InjOn f P.support := fun m hm m' hm' eq ↦ by
    have same : digits ⟨m, hm⟩ = digits ⟨m', hm'⟩ :=
      finFunctionFinEquiv.injective (Fin.ext (by rwa [number, number]))
    ext i
    simpa [digits] using congrFun same (e i)
  rintro _ ⟨m, rfl⟩
  by_cases hm : m ∈ P.support
  · refine ⟨f m, ?_⟩
    rw [image, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m hm,
      Polynomial.coeff_monomial_same]
    exact fun m' hm' ne ↦ Polynomial.coeff_monomial_of_ne _ (injective.ne hm hm' ne.symm)
  · exact ⟨_, Polynomial.coeff_natDegree_succ_eq_zero.trans (notMem_support_iff.1 hm).symm⟩

namespace Size

variable {σ : GrowthScale} {s g : ℕ}

section Coefficients

variable {S : Set K}

section OneVariable

open Polynomial

variable (g S) in
def factorCoeffs : Set K :=
  {c | ∃ q r : K[X], r.Monic ∧ q * r ∈ smallPolyValues g (insert .X (Polynomial.C '' S)) ∧
    c ∈ range q.coeff}

theorem map_mem_smallPolyValues_smallRoots [IsAlgClosed K'] (φ : K →+* K') {c : K}
    (hc : c ∈ factorCoeffs (σ s) S) :
    φ c ∈ smallPolyValues (σ (s + 3)) (smallRoots (σ s) (φ '' S)) := by
  classical
  obtain ⟨q, r, monic, small, i, eq⟩ : φ c ∈ factorCoeffs (σ s) (φ '' S) := by
    obtain ⟨q, r, monic, small, i, rfl⟩ := hc
    exact ⟨q.map φ, r.map φ, monic.map φ, (image_polynomialMap_smallPolyValues φ).le
      ⟨_, small, Polynomial.map_mul φ⟩, i, q.coeff_map ..⟩
  set T := smallRoots (σ s) (φ '' S)
  have leading : q.leadingCoeff ∈ smallPolyValues (σ s) T := by
    rw [← leadingCoeff_mul_monic monic]
    exact smallPolyValues_mono le_rfl (by small) (polynomial_coeff_mem_smallPolyValues small _)
  have roots (a : q.roots) : ↑a ∈ T :=
    have ⟨ne, root⟩ := mem_roots'.1 (Multiset.coe_mem (x := a))
    ⟨q * r, small, mul_ne_zero ne monic.ne_zero, root.dvd (dvd_mul_right ..)⟩
  have few : Fintype.card q.roots ≤ σ s := by
    grw [Multiset.card_coe, card_roots', ← natDegree_le_of_mem_smallPolyValues small]
    exact natDegree_le_natDegree (degree_le_mul_left q monic.ne_zero)
  have product : .C q.leadingCoeff * ∏ a : q.roots, (.X - .C a.1) ∈
      smallPolyValues (σ (s + 3)) (insert .X (Polynomial.C '' T)) := by
    small
  rw [Finset.prod_eq_multiset_prod, q.roots.map_univ (.X - .C · : K' → K'[X]),
    ← (IsAlgClosed.splits q).eq_prod_roots] at product
  exact eq ▸ polynomial_coeff_mem_smallPolyValues product i

theorem isIntegral_of_mem_factorCoeffs {c : K} (hc : c ∈ factorCoeffs g ∅) : IsIntegral ℤ c := by
  obtain ⟨q, r, monic, small, i, rfl⟩ := hc
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun O _ ↦ O.mem_of_valuation_le_one _ ?_
  let N := O.valuation.discNorm 1
  have coeff_le (p : K[X]) (j) : O.valuation (p.coeff j) ≤ N p := by
    simpa using O.valuation.mul_pow_le_discNorm (ρ := 1) p j
  have one_le : 1 ≤ N r := by simpa [monic.leadingCoeff] using coeff_le r r.natDegree
  calc O.valuation (q.coeff i) ≤ N q * N r := le_mul_of_le_of_one_le (coeff_le q i) one_le
    _ = N (q * r) := (map_mul ..).symm
    _ ≤ 1 := smallPolyValues_subset_subring (B := N.integer)
      (by simp [N, Valuation.mem_integer_iff]) small

theorem factorCoeffs_subset_smallPolyValues {t : ℕ} (le : s + 4 ≤ t := by omega) :
    factorCoeffs (σ s) (∅ : Set ℚ) ⊆ smallPolyValues (σ t) ∅ := fun c hc ↦ by
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_of_mem_factorCoeffs hc)
  have polynomial : (n : ℂ) ∈ smallPolyValues (σ (s + 3)) (smallRoots (σ s) ∅) := by
    simpa using map_mem_smallPolyValues_smallRoots (Rat.castHom ℂ) hc
  have exponent : (σ s + 1 + 1) * σ (s + 3) ≤ σ (s + 4) := by small
  refine intCast_mem_smallPolyValues (natAbs_le_iff_norm_le.2 ?_)
  calc ‖n‖ ≤ (2 * 2 ^ (σ s + 1)) ^ σ (s + 3) := by
        simpa using! absoluteValue_le_of_mem_smallPolyValues (NormedField.toAbsoluteValue ℂ)
          (one_le_pow₀ one_le_two) (fun _ ↦ norm_le_of_mem_smallRoots) polynomial
    _ ≤ (2 ^ σ t : ℕ) := mod_cast by grw [← σ.mono le, ← exponent, pow_mul, ← pow_succ']

end OneVariable

theorem exists_smul_coeff_mem_factorCoeffs [Fintype τ] (card : Fintype.card τ ≤ σ.dim s)
    {P Q : MvPolynomial τ K} (small : P ∈ smallPolysOver (σ s) S τ) (ne : P ≠ 0) (dvd : Q ∣ P) :
    ∃ c ≠ (0 : K), (c • Q).totalDegree ≤ σ s ∧
      ∀ m, (c • Q).coeff m ∈ factorCoeffs (σ (s + 5)) S := by
  let e := Fintype.equivFin τ
  let φ : MvPolynomial τ K →ₐ[K] Polynomial K := aeval fun i ↦ .X ^ σ (s + 1) ^ (e i : ℕ)
  have degree {G} (dvd : G ∣ P) : G.totalDegree ≤ σ s :=
    (totalDegree_le_of_dvd_of_isDomain dvd ne).trans (totalDegree_le_of_mem_smallPolysOver small)
  have keeps {G} (dvd : G ∣ P) : range G.coeff ⊆ range (φ G).coeff :=
    range_coeff_subset_aeval_X_pow e (σ.lt_size_succ_of_le_size (degree dvd))
  let T : Set (Polynomial K) := insert .X (.C '' S)
  have images : MapsTo φ (C '' S ∪ range X) (smallPolyValues (σ (s + 3)) T) := by
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_smallPolyValues_of_mem (.inr ⟨c, hc, by simp [φ]⟩)
    · simpa [φ, T] using by small [(e i).2.le.trans card]
  have image : φ P ∈ smallPolyValues (σ (s + 5)) T :=
    mem_smallPolyValues_trans (map_mem_smallPolyValues φ images (by small)) subset_rfl
  obtain ⟨R, rfl⟩ := dvd
  have R_ne : φ R ≠ 0 := fun zero ↦ right_ne_zero_of_mul ne <| ext _ _ fun m ↦ by
    simpa [zero, eq_comm] using keeps (dvd_mul_left ..) ⟨m, rfl⟩
  let c := (φ R).leadingCoeff
  have c_ne : c ≠ 0 := by simpa [c]
  have monic : (φ R * .C c⁻¹).Monic := (φ R).monic_mul_leadingCoeff_inv R_ne
  have product : φ (c • Q) * (φ R * .C c⁻¹) ∈ smallPolyValues (σ (s + 5)) T := by
    simpa [mul_comm _ (Polynomial.C _), ← Polynomial.smul_eq_C_mul, c_ne] using image
  have dvd : c • Q ∣ Q * R := ⟨c⁻¹ • R, by simp [c_ne]⟩
  exact ⟨c, c_ne, degree dvd, fun m ↦ ⟨φ (c • Q), _, monic, product, keeps dvd ⟨m, rfl⟩⟩⟩

end Coefficients

end Size
