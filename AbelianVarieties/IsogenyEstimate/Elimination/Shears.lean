import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

open MvPolynomial IsogenyEstimate.G

namespace ShearsAndZeroSets

variable {n : ℕ}

theorem shear_hom (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (shear j c i).IsHomogeneous 1 := by
  unfold shear
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem shearInv_hom (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (shearInv j c i).IsHomogeneous 1 := by
  unfold shearInv
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem mvNorm_X' (i : Fin n) : mvNorm (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, PolynomialNormAndLatticeGenerators.mvNorm_monomial]; rfl

theorem C_mul_X_eq (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem shear_norm (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvNorm (shear j c i) ≤ b + 1 := by
  unfold shear
  split_ifs
  · calc mvNorm (X i + C (c i : ℤ) * X j)
        ≤ mvNorm (X i : MvPolynomial (Fin n) ℤ) + mvNorm (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _
      _ ≤ b + 1 := by
          rw [mvNorm_X', C_mul_X_eq, PolynomialNormAndLatticeGenerators.mvNorm_monomial, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvNorm_X']; omega

theorem shearInv_norm (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvNorm (shearInv j c i) ≤ b + 1 := by
  unfold shearInv
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc mvNorm (X i + C (-(c i : ℤ)) * X j)
        ≤ mvNorm (X i : MvPolynomial (Fin n) ℤ) +
            mvNorm (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _
      _ ≤ b + 1 := by
          rw [mvNorm_X', C_mul_X_eq, PolynomialNormAndLatticeGenerators.mvNorm_monomial, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvNorm_X']; omega

theorem shear_shearInv (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (shear j c) (bind₁ (shearInv j c) H) = H := by
  have h : (fun i => bind₁ (shear j c) (shearInv j c i)) = X := by
    funext i
    unfold shearInv
    split_ifs with hi
    · simp [shear, hi]
    · simp [shear, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem shearInv_shear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (shearInv j c) (bind₁ (shear j c) H) = H := by
  have h : (fun i => bind₁ (shearInv j c) (shear j c i)) = X := by
    funext i
    unfold shear
    split_ifs with hi
    · simp [shearInv, hi]
    · simp [shearInv, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem deg_shear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (shear j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (G4subst_holds _ _ H _).2 (fun i => (shear_hom j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (shearInv j c) (bind₁ (shear j c) H)).totalDegree := by
          rw [shearInv_shear]
      _ ≤ _ := (G4subst_holds _ _ _ _).2 (fun i => (shearInv_hom j c i).totalDegree_le)

theorem deg_shearInv (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (shearInv j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (G4subst_holds _ _ H _).2 (fun i => (shearInv_hom j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (shear j c) (bind₁ (shearInv j c) H)).totalDegree := by
          rw [shear_shearInv]
      _ ≤ _ := (G4subst_holds _ _ _ _).2 (fun i => (shear_hom j c i).totalDegree_le)

theorem hc_bind (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem eval_single_hom (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have hdeg : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [hij, h]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra hne
        simp only [not_exists, not_and, not_not] at hne
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hij), hne i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact hdeg
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeff_single_eq (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [eval_single_hom j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    ite_eq_left (Finsupp.degree_single _ _)]

theorem eval_bind' (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_shear (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (shear j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (shear j c i)) (homogeneousComponent D F) := by
  rw [coeff_single_eq, hc_bind _ (shear_hom j c), eval_bind']

theorem vec_above (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (shear j c i)) = Pi.single j' 1 := by
  funext i
  unfold shear
  split_ifs with hi
  · simp [(hi.trans hj).ne, hj.ne]
  · simp

theorem vars_shear (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (shear j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold shear at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem lead_shear (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : HasPurePowerLeadingTerm j' H) : HasPurePowerLeadingTerm j' (bind₁ (shear j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (shear j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases vars_shear j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [deg_shear, coeff_shear, vec_above j j' hj c, ← coeff_single_eq]
    exact hL.2

theorem pderiv_shear (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (shear j c) H) = bind₁ (shear j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (shear j c k) = bind₁ (shear j c) (pderiv j' (X k)) := by
      unfold shear
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, hkj, hj.ne]
        · simp [pderiv_X, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end ShearsAndZeroSets

open ShearsAndZeroSets in
theorem E1b_holds : E1b := by
  intro n j c b hc H
  exact ⟨deg_shear j c H, deg_shearInv j c H,
    (G4subst_holds _ _ H (shear j c)).1 (b + 1) (by omega) (shear_norm j c b hc),
    (G4subst_holds _ _ H (shearInv j c)).1 (b + 1) (by omega) (shearInv_norm j c b hc),
    shear_shearInv j c H, shearInv_shear j c H,
    fun j' hj => ⟨lead_shear j j' hj c H, pderiv_shear j j' hj c H⟩⟩


namespace ShearsAndZeroSets

variable {n : ℕ}

noncomputable def wz (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

end ShearsAndZeroSets

end IsogenyEstimate.E
