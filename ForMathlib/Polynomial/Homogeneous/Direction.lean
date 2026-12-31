import ForMathlib.Polynomial.Homogeneous.Basic
import ForMathlib.Polynomial.Homogeneous.Homogenize
later_mathlib

open Set

theorem Nat.lt_encard_image_cast_Iic {R : Type*} [AddMonoidWithOne R] [CharZero R] {d g : ℕ}
    (le : d ≤ g) : d < ((Nat.cast : ℕ → R) '' Iic g).encard := by
  rw [Nat.cast_injective.encard_image, ← Finset.coe_Iic, encard_coe_eq_coe_finsetCard, Nat.card_Iic]
  exact_mod_cast Nat.lt_succ_of_le le

namespace MvPolynomial

variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]

theorem homogeneousComponent_totalDegree_ne_zero {P : MvPolynomial ι R} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨m, hm, top⟩ : ∃ m ∈ P.support, P.totalDegree = m.degree :=
    Finset.exists_mem_eq_sup _ (support_nonempty.mpr hP) _
  exact ne_zero_iff.mpr ⟨m, by simpa [coeff_homogeneousComponent, top] using hm⟩

noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X

@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _

theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  have degree_le : (map (algebraMap R A) P).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (support_map_subset _ P)
  simpa [onLine, aeval_map_algebraMap] using
    aeval_natDegree_le (n := 1) _ degree_le (fun i ↦ .C (y i) + v i • .X) fun _ ↦ by compute_degree

theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  refine hH.induction_on_mul_X (motive := fun d H ↦
    (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H)) (by simp) (by simp)
    (fun _ _ _ hf hg ↦ by simp [hf, hg]) fun d H i hH ih ↦ ?_
  rw [map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
    ((natDegree_onLine_le y v H).trans hH.totalDegree_le) (by rw [onLine_X]; compute_degree), ih]
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

theorem coeff_onLine_totalDegree (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff P.totalDegree =
      algebraMap R A (eval v (homogeneousComponent P.totalDegree P)) := by
  nth_rw 1 [← P.sum_homogeneousComponent]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_range_succ,
    (homogeneousComponent_isHomogeneous _ P).coeff_onLine, add_eq_right]
  refine Finset.sum_eq_zero fun d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  grw [natDegree_onLine_le, (homogeneousComponent_isHomogeneous d P).totalDegree_le]
  exact Finset.mem_range.1 hd

theorem isMonicOfDegree_smul_onLine [Nontrivial A] (y : ι → A) {v : ι → R} {P : MvPolynomial ι R}
    {c : R} (inverse : c * eval v (homogeneousComponent P.totalDegree P) = 1) :
    (c • onLine y v P).IsMonicOfDegree P.totalDegree := by
  refine (Polynomial.isMonicOfDegree_iff ..).2
    ⟨(Polynomial.natDegree_smul_le _ _).trans (natDegree_onLine_le y v P), ?_⟩
  rw [Polynomial.coeff_smul, coeff_onLine_totalDegree, Algebra.smul_def, ← map_mul,
    inverse, map_one]

theorem exists_eval_ne_zero_of_lt_encard [IsDomain R] [Finite ι] {P : MvPolynomial ι R} (hP : P ≠ 0)
    {T : Set R} (hT : P.totalDegree < T.encard) : ∃ x : ι → R, (∀ i, x i ∈ T) ∧ eval x P ≠ 0 := by
  obtain ⟨S, subset, card⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  lift S to Finset R using finite_of_encard_eq_coe (k := P.totalDegree + 1) card
  have degree_lt (i) : P.degreeOf i < S.card :=
    (degreeOf_le_totalDegree P i).trans_lt
      (Nat.lt_of_succ_le (mod_cast card.ge.trans_eq (encard_coe_eq_coe_finsetCard S)))
  by_contra! vanish
  exact hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S) degree_lt fun x mem ↦
    vanish x (subset <| mem ·))

theorem exists_eval_homogeneousComponent_ne_zero [IsDomain R] [Finite ι] {P : MvPolynomial ι R}
    (hP : P ≠ 0) (l : ι) {T : Set R} (hT : P.totalDegree < T.encard) :
    ∃ v : ι → R, v l = 1 ∧ (∀ i ≠ l, v i ∈ T) ∧
      eval v (homogeneousComponent P.totalDegree P) ≠ 0 := by
  classical
  set H := homogeneousComponent P.totalDegree P
  let e : ι ≃ Option {i // i ≠ l} := (Equiv.optionSubtypeNe l).symm
  have form : (rename e H).IsHomogeneous P.totalDegree :=
    (homogeneousComponent_isHomogeneous _ P).rename_isHomogeneous
  have form_ne : rename e H ≠ 0 := (map_ne_zero_iff _ (rename_injective e e.injective)).2
    (homogeneousComponent_totalDegree_ne_zero hP)
  let Q := dehomogenize (rename e H)
  obtain ⟨x, mem, ne : eval x Q ≠ 0⟩ :=
    exists_eval_ne_zero_of_lt_encard (form.dehomogenize_ne_zero form_ne)
    (hT.trans_le' (mod_cast form.totalDegree_dehomogenize_le))
  let v (i : ι) : R := (e i).elim 1 x
  have value : eval x Q = eval v H :=
    (aeval_dehomogenize (x := (Option.elim · 1 x)) rfl _).trans (aeval_rename ..)
  have v_mem (i) (hi : i ≠ l) : v i ∈ T := by simpa [v, e, hi] using mem ⟨i, hi⟩
  exact ⟨v, by simp [v, e], v_mem, by rwa [← value]⟩

theorem isIntegral_of_sub_smul_mem [Nontrivial A] {P : MvPolynomial ι R} {v : ι → R}
    (unit : IsUnit (eval v (homogeneousComponent P.totalDegree P))) {x : ι → A} {l : ι}
    (root : aeval x P = 0) {B : Subalgebra R A} (sheared : ∀ i, x i - v i • x l ∈ B) (j : ι) :
    IsIntegral B (x j) := by
  let y (i : ι) : B := ⟨_, sheared i⟩
  have value : Polynomial.aeval (x l) (onLine y v P) = 0 := by
    refine (comp_aeval_apply _ ((Polynomial.aeval (R := B) (x l)).restrictScalars R) P).trans ?_
    simpa [y, AlgHom.map_smul_of_tower] using root
  have integral : IsIntegral B (x l) :=
    ⟨_, (isMonicOfDegree_smul_onLine y unit.val_inv_mul).monic,
      by simp [← Polynomial.aeval_def, AlgHom.map_smul_of_tower, value]⟩
  simpa [y] using (isIntegral_algebraMap (x := y j) (A := A)).add (integral.smul (v j))

end MvPolynomial
