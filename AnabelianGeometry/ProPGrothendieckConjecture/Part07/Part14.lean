import AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Polynomial IntermediateField

section
variable {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω]

theorem exists_valuationSubring_valuation_sub_const_lt_one (t : Ω) (ht : Transcendental A t) (a : A) :
    ∃ V : ValuationSubring Ω, V ≠ ⊤ ∧ (∀ c : A, algebraMap A Ω c ∈ V) ∧ V.valuation (t - algebraMap A Ω a) < 1 := by
  let R : Subring Ω := (aeval (R := A) t).range.toSubring
  have hm : t - algebraMap A Ω a ∈ R := ⟨X - C a, by simp⟩
  have hI : Ideal.span {(⟨_, hm⟩ : R)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨⟨_, P, rfl⟩, h⟩
    have h1 : aeval t ((X - C a) * P - 1) = 0 := by
      have := congrArg Subtype.val h
      simp only [map_sub, map_mul, aeval_X, aeval_C, map_one]
      exact sub_eq_zero.2 this
    have h2 := transcendental_iff.1 ht _ h1
    have := congrArg (eval a) h2
    simp at this
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h3 : V.valuation (t - algebraMap A Ω a) < 1 := h2 ⟨_, Ideal.subset_span rfl, rfl⟩
  refine ⟨V, ?_, fun c => h1 ⟨C c, by simp⟩, h3⟩
  rintro rfl
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 h3 with h | h
  · exact ht (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap a)
  · exact h (ValuationSubring.mem_top _)

theorem valuation_eq_one_of_mem_of_inv_mem₉ (V : ValuationSubring Ω) {x : Ω} (h0 : x ≠ 0) (h1 : x ∈ V) (h2 : x⁻¹ ∈ V) : V.valuation x = 1 := by
  apply le_antisymm ((V.valuation_le_one_iff x).2 h1)
  have := (V.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at this
  exact (inv_le_one₀ (by simpa [pos_iff_ne_zero] using h0)).1 this

theorem valuation_aeval_eq_pow_rootMultiplicity₃ (V : ValuationSubring Ω) (t : Ω) (a : A) (hA : ∀ c : A, algebraMap A Ω c ∈ V)
    (ha : V.valuation (t - algebraMap A Ω a) < 1) (P : A[X]) (hP : P ≠ 0) :
    V.valuation (aeval t P) = V.valuation (t - algebraMap A Ω a) ^ P.rootMultiplicity a := by
  have htV : t ∈ V := by
    have := V.add_mem _ _ ((V.valuation_le_one_iff _).1 ha.le) (hA a)
    simpa using this
  have hall : ∀ T : A[X], aeval t T ∈ V := by
    intro T
    induction T using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact V.add_mem _ _ hp hq
    | monomial n c => rw [aeval_monomial]; exact V.mul_mem _ _ (hA c) (pow_mem htV n)
  obtain ⟨S, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  have h3 : S.eval a ≠ 0 := fun h => h2 (dvd_iff_isRoot.2 h)
  obtain ⟨T, hT⟩ := X_sub_C_dvd_sub_C_eval (p := S) (a := a)
  have h4 : aeval t S = algebraMap A Ω (S.eval a) + (t - algebraMap A Ω a) * aeval t T := by
    have := congrArg (aeval t) hT
    simp only [map_sub, map_mul, aeval_X, aeval_C] at this
    rw [← this]; ring
  have h5 : V.valuation (algebraMap A Ω (S.eval a)) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem₉ V (by simpa using h3) (hA _) (by rw [← map_inv₀]; exact hA _)
  have h6 : V.valuation (aeval t S) = 1 := by
    rw [h4, Valuation.map_add_eq_of_lt_left, h5]
    rw [h5, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (hall T))) ha
  conv_lhs => rw [h1]
  simp [h6]

theorem exists_eq_pow_of_dvd_rootMultiplicity [IsAlgClosed A] (R : A[X]) (N : ℕ) (hN : N ≠ 0) (h : ∀ a, N ∣ R.rootMultiplicity a) :
    ∃ S : A[X], R = S ^ N := by
  classical
  choose k hk using h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq R.leadingCoeff (Nat.pos_of_ne_zero hN)
  refine ⟨C c * ∏ a ∈ R.roots.toFinset, (X - C a) ^ k a, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots, prod_multiset_root_eq_finset_root]
  rw [mul_pow, ← C_pow, hc, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hk, ← pow_mul, mul_comm]

theorem exists_mem_adjoin_pow_eq_of_valuation_eq [IsAlgClosed A] (t : Ω) (ht : Transcendental A t) (N : ℕ) (hN : N ≠ 0) (r : Ω) (hr : r ≠ 0)
    (hx : r ^ N ∈ A⟮t⟯) (h : ∀ V : ValuationSubring Ω, V ≠ ⊤ → (∀ c : A, algebraMap A Ω c ∈ V) →
      ∃ y ∈ A⟮t⟯, V.valuation r = V.valuation y) : ∃ y ∈ A⟮t⟯, r ^ N = y ^ N := by
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff A _).1 hx
  have hx0 : r ^ N ≠ 0 := pow_ne_zero _ hr
  have hQ : aeval t Q ≠ 0 := fun h => hx0 (by rw [hPQ, h, div_zero])
  have hR : aeval t (P * Q ^ (N - 1)) = (r * aeval t Q) ^ N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    rw [mul_pow, hPQ]; simp [pow_succ]; field_simp
  have hR0 : P * Q ^ (N - 1) ≠ 0 := fun h => by
    rw [h, map_zero] at hR; exact pow_ne_zero _ (mul_ne_zero hr hQ) hR.symm
  obtain ⟨S, hS⟩ := exists_eq_pow_of_dvd_rootMultiplicity (P * Q ^ (N - 1)) N hN fun a => by
    obtain ⟨V, h1, h2, h3⟩ := exists_valuationSubring_valuation_sub_const_lt_one t ht a
    obtain ⟨y, hy, hv⟩ := h V h1 h2
    obtain ⟨P', Q', rfl⟩ := (mem_adjoin_simple_iff A _).1 hy
    have hy0 : aeval t P' / aeval t Q' ≠ 0 := fun h => by
      rw [h, map_zero] at hv; exact hr (by simpa using hv)
    have hP' : P' ≠ 0 := by rintro rfl; simp at hy0
    have hQ' : Q' ≠ 0 := by rintro rfl; simp at hy0
    have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
    have e := valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hR0
    have w0 : V.valuation (t - algebraMap A Ω a) ≠ 0 := by
      simpa [sub_eq_zero] using fun h : t = algebraMap A Ω a => ht (h ▸ isAlgebraic_algebraMap a)
    rw [hR, map_pow, map_mul, hv, map_div₀, valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hP', valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hQ',
      valuation_aeval_eq_pow_rootMultiplicity₃ V t a h2 h3 _ hQ0, div_mul_eq_mul_div, div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ w0)),
      ← pow_add, ← pow_mul, ← pow_mul, ← pow_add] at e
    have e' := pow_right_injective₀ (pos_iff_ne_zero.2 w0) h3.ne e
    exact (Nat.dvd_add_left (Dvd.intro_left _ rfl)).1 (e' ▸ Dvd.intro_left _ rfl)
  refine ⟨aeval t S / aeval t Q, (mem_adjoin_simple_iff A _).2 ⟨_, _, rfl⟩, ?_⟩
  rw [div_pow, ← map_pow, ← hS, hR, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hQ)]
end

end FinitelyGeneratedFields
end ProPGrothendieck
