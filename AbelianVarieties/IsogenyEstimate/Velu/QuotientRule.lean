import AbelianVarieties.IsogenyEstimate.Velu.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.V.RatFuncLeadingTerm

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

theorem ratFuncDeriv_div (p q : K[X]) (hq : q ≠ 0) :
    ratFuncDeriv (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (derivative p * q - p * derivative q) /
        (algebraMap K[X] (RatFunc K) q) ^ 2 := by
  set z := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q with hzdef
  have hv : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hv' := RatFunc.algebraMap_ne_zero hv
  have key : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective K
    have hz := RatFunc.num_div_denom z
    rw [hzdef, div_eq_div_iff hv' hq'] at hz
    rw [map_mul, map_mul]; exact hz
  have key' := congrArg derivative key
  simp only [derivative_mul] at key'
  unfold ratFuncDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hv') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * key' - (derivative z.denom * q + derivative q * z.denom) * key

theorem sum_proper {ι : Type*} (s : Finset ι) (h : ι → RatFunc K)
    (hh : ∀ i ∈ s, ∃ u v : K[X], v.Monic ∧ u.degree < v.degree ∧
      h i = algebraMap K[X] (RatFunc K) u / algebraMap K[X] (RatFunc K) v) :
    ∃ U B : K[X], B.Monic ∧ U.degree < B.degree ∧
      ∑ i ∈ s, h i = algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, monic_one, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨U, B, hB, hUB, hs⟩ := ih (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    obtain ⟨u, v, hv, huv, hi⟩ := hh a (Finset.mem_insert_self a s)
    refine ⟨u * B + U * v, v * B, hv.mul hB, ?_, ?_⟩
    · have hB0 : B.degree ≠ ⊥ := degree_ne_bot.2 hB.ne_zero
      have hv0 : v.degree ≠ ⊥ := degree_ne_bot.2 hv.ne_zero
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hB0 huv
      · rw [degree_mul, degree_mul, add_comm v.degree]; exact WithBot.add_lt_add_right hv0 hUB
    · rw [Finset.sum_insert ha, hs, hi, div_add_div _ _ (RatFunc.algebraMap_ne_zero hv.ne_zero)
        (RatFunc.algebraMap_ne_zero hB.ne_zero)]
      simp only [map_mul, map_add]
      ring

section Curve

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

theorem cstar_finite (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (Cstar l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (Leg l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem term_proper (a b c : Om) : ∃ u v : Om[X], v.Monic ∧ u.degree < v.degree ∧
    algebraMap Om (RatFunc Om) a / (RatFunc.X - algebraMap Om (RatFunc Om) b) +
      2 * algebraMap Om (RatFunc Om) c / (RatFunc.X - algebraMap Om (RatFunc Om) b) ^ 2 =
    algebraMap Om[X] (RatFunc Om) u / algebraMap Om[X] (RatFunc Om) v := by
  refine ⟨C a * (X - C b) + C (2 * c), (X - C b) ^ 2, (monic_X_sub_C b).pow 2, ?_, ?_⟩
  · have h1 : (C a * (X - C b) + C (2 * c)).degree ≤ 1 := by compute_degree
    refine h1.trans_lt ?_
    rw [degree_pow, degree_X_sub_C]
    decide
  · have hne : (RatFunc.X - algebraMap Om (RatFunc Om) b) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero b)
    simp only [map_add, map_mul, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_ofNat]
    field_simp

theorem veluX_eq_div_monic (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    ∃ U B : Om[X], B.Monic ∧ U.degree < B.degree ∧
      VeluX₂ l C = algebraMap Om[X] (RatFunc Om) (X * B + U) / algebraMap Om[X] (RatFunc Om) B := by
  obtain ⟨U, B, hB, hUB, hs⟩ := sum_proper (cstar_finite l C).toFinset
    (fun T => algebraMap Om (RatFunc Om) ((derivative (f l)).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) +
      2 * algebraMap Om (RatFunc Om) ((f l).eval (xc T)) /
        (RatFunc.X - algebraMap Om (RatFunc Om) (xc T)) ^ 2) (fun T _ => term_proper _ _ _)
  refine ⟨U, B, hB, hUB, ?_⟩
  rw [VeluX₂, finsum_mem_eq_finite_toFinset_sum _ (cstar_finite l C), hs, map_add, map_mul,
    RatFunc.algebraMap_X, add_div, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hB.ne_zero)]

theorem f_squarefree {l : Om} (hl0 : l ≠ 0) (hl1 : l ≠ 1) : Squarefree (f l) := by
  have e : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [e]
  refine Separable.squarefree ((separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_)
  · exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num : (0 : Om) - 1 ≠ 0).isUnit
  · exact IsCoprime.mul_left
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hl0)).isUnit)
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (Ne.symm hl1)).isUnit)

theorem ord_ne_zero (l : Om) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C] :
    (ord l C : Om) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.card_pos (α := C)).ne'

end Curve

theorem key5 [CharZero K] {f A B : K[X]} (c : K) (hf : Squarefree f) (hcop : IsCoprime A B)
    (hA : 0 < A.natDegree)
    (h : f * (derivative A * B - A * derivative B) ^ 2 = A ^ 2 * (A + C c * B) * B) : False := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hAu : ¬ IsUnit A := fun hu => by
    rw [natDegree_eq_zero_of_isUnit hu] at hA; exact lt_irrefl 0 hA
  obtain ⟨π, hπ, hπA⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA0
  obtain ⟨k, u, hu, hAk⟩ := WfDvdMonoid.max_power_factor hA0 hπ
  have hπB : ¬ π ∣ B := fun hB => hπ.not_isUnit (hcop.isUnit_of_dvd' hπA hB)
  have hp : Prime π := hπ.prime
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    rcases k with _ | j
    · exfalso; rw [pow_zero, one_mul] at hAk; exact hu (hAk ▸ hπA)
    · exact ⟨j, rfl⟩
  set w := C ((j : K) + 1) * derivative π * u * B + π * (derivative u * B - u * derivative B)
    with hw
  have hW : derivative A * B - A * derivative B = π ^ j * w := by
    rw [hAk, hw]
    simp only [derivative_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hπw : ¬ π ∣ w := by
    intro hd
    have h1 : π ∣ C ((j : K) + 1) * derivative π * u * B := by
      have := dvd_sub hd (dvd_mul_right π (derivative u * B - u * derivative B))
      rwa [hw, add_sub_cancel_right] at this
    have hπ0 : 0 < π.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hπ)
    rcases hp.dvd_or_dvd h1 with h1 | h1
    · rcases hp.dvd_or_dvd h1 with h1 | h1
      · rcases hp.dvd_or_dvd h1 with h1 | h1
        · have hu1 : IsUnit (C ((j : K) + 1)) := isUnit_C.2 (Ne.isUnit (Nat.cast_add_one_ne_zero j))
          exact hπ.not_isUnit (isUnit_of_dvd_unit h1 hu1)
        · have hd0 : derivative π ≠ 0 := fun h0 => by
            rw [derivative_eq_zero.1 h0] at hπ0; exact lt_irrefl 0 hπ0
          have := natDegree_le_of_dvd h1 hd0
          have := natDegree_derivative_le π
          omega
      · exact hu h1
    · exact hπB h1
  rw [hW] at h
  have h' : π ^ (2 * j) * (f * w ^ 2) = π ^ (2 * j) * (π ^ 2 * (u ^ 2 * (A + C c * B) * B)) := by
    linear_combination h + (A + π ^ (j + 1) * u) * (A + C c * B) * B * hAk
  have h2 := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h'
  have hcop2 : IsCoprime (π ^ 2) (w ^ 2) := ((hπ.coprime_iff_not_dvd).2 hπw).pow
  have hf2 : π ^ 2 ∣ f := hcop2.dvd_of_dvd_mul_right ⟨_, h2⟩
  exact hπ.not_isUnit (hf π (by rw [← sq]; exact hf2))

theorem v5_of (hV2a : V2a) : V5 := by
  intro Om _ _ _ l hl0 hl1 C _ hD
  have hQR : Q l C ^ 3 = R l C ^ 2 := by
    simp [D2, VariableQ, VariableR, vel] at hD
    linear_combination hD
  have hn := ord_ne_zero l C
  obtain ⟨r, hQ, hR⟩ : ∃ r : Om, Q l C = r ^ 2 ∧ R l C = r ^ 3 := by
    by_cases hq : Q l C = 0
    · refine ⟨0, by simp [hq], ?_⟩
      have : R l C ^ 2 = 0 := by rw [← hQR, hq]; ring
      simpa using this
    · refine ⟨R l C / Q l C, ?_, ?_⟩
      · field_simp
        linear_combination hQR
      · field_simp
        linear_combination R l C * hQR
  obtain ⟨e, he⟩ : ∃ e : Om, e = (ord l C : Om) * r - a2 l / 3 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : Om, e2 = -(a2 l / 3) - 2 * (ord l C : Om) * r := ⟨_, rfl⟩
  have hQd : 9 * (ord l C : Om) ^ 2 * Q l C = a2 l ^ 2 - 3 * (l - 5 * t1 l C) := by
    unfold Q; field_simp
  have hRd : 2 * (ord l C : Om) ^ 3 * R l C =
      2 * a2 l ^ 3 / 27 - a2 l * (l - 5 * t1 l C) / 3 + (-4 * a2 l * t1 l C - 7 * t2 l C) := by
    unfold R; field_simp
  have c1 : l - 5 * t1 l C = e ^ 2 + 2 * e * e2 := by
    rw [he, he2]; linear_combination (1 / 3 : Om) * hQd - 3 * (ord l C : Om) ^ 2 * hQ
  have c0 : -4 * a2 l * t1 l C - 7 * t2 l C = -(e ^ 2 * e2) := by
    have := c1
    rw [he, he2] at this ⊢
    linear_combination -hRd + 2 * (ord l C : Om) ^ 3 * hR + (a2 l / 3) * this
  have c2 : a2 l = -(2 * e + e2) := by rw [he, he2]; ring
  have hg : g l C = (X - Polynomial.C e) ^ 2 * (X - Polynomial.C e2) := by
    rw [g, c0, c1, c2]
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨U, B, hB, hUB, hX⟩ := veluX_eq_div_monic l C
  have h2 := hV2a Om l hl0 hl1 C
  rw [hg] at h2
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h2
  set A := X * B + U - Polynomial.C e * B with hA
  have hB0 := hB.ne_zero
  have hdegA : A.natDegree = B.natDegree + 1 := by
    have hXB : (X * B).natDegree = B.natDegree + 1 := by
      exact natDegree_X_mul hB0
    have hlow : (U - Polynomial.C e * B).natDegree < (X * B).natDegree := by
      rw [hXB]
      have := natDegree_le_natDegree hUB.le
      have := natDegree_C_mul_le e B
      have := natDegree_sub_le U (Polynomial.C e * B)
      omega
    rw [show A = X * B + (U - Polynomial.C e * B) by rw [hA]; ring,
      natDegree_add_eq_left_of_natDegree_lt hlow, hXB]
  have hA0 : A ≠ 0 := by intro h0; rw [h0] at hdegA; simp at hdegA
  obtain ⟨A1, hA1⟩ := gcd_dvd_left A B
  obtain ⟨B1, hB1⟩ := gcd_dvd_right A B
  have hcop0 := isCoprime_div_gcd_div_gcd (p := A) hB0
  have hG0 : gcd A B ≠ 0 := gcd_ne_zero_of_right hB0
  generalize gcd A B = G at hA1 hB1 hcop0 hG0
  have hcop : IsCoprime A1 B1 := by
    rw [hA1, hB1, mul_div_cancel_left₀ _ hG0, mul_div_cancel_left₀ _ hG0] at hcop0
    exact hcop0
  have hA10 : A1 ≠ 0 := by rintro rfl; rw [mul_zero] at hA1; exact hA0 hA1
  have hB10 : B1 ≠ 0 := by rintro rfl; rw [mul_zero] at hB1; exact hB0 hB1
  have hdeg1 : A1.natDegree = B1.natDegree + 1 := by
    rw [hA1, natDegree_mul hG0 hA10] at hdegA
    rw [hB1, natDegree_mul hG0 hB10] at hdegA
    omega
  have hXr : VeluX₂ l C = algebraMap Om[X] (RatFunc Om) (A1 + Polynomial.C e * B1) /
      algebraMap Om[X] (RatFunc Om) B1 := by
    rw [hX, show X * B + U = G * (A1 + Polynomial.C e * B1) by
        linear_combination hA1 - hA + Polynomial.C e * hB1,
      hB1, map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hG0)]
  rw [hXr, ratFuncDeriv_div _ _ hB10] at h2
  have hB1' := RatFunc.algebraMap_ne_zero hB10
  refine key5 (e - e2) (f_squarefree hl0 hl1) hcop (by omega) ?_
  apply RatFunc.algebraMap_injective Om
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add] at h2
  simp only [map_mul, map_pow, map_add, map_sub, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C] at h2 ⊢
  field_simp at h2
  linear_combination h2

end

end IsogenyEstimate.V.RatFuncLeadingTerm
