import Functoriality.SmallRank.LFunctions.LocalFactors.Statement
section
open Set MeasureTheory Metric
namespace LocalFactorsTheory
variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [MeasurableSpace k] [BorelSpace k] {μ : Measure k} [μ.IsAddHaarMeasure] {q : ℝ} {ψ : AddChar k Circle}

structure LF (μ : Measure k) (q : ℝ) (ψ : AddChar k Circle) : Prop where
  hq : 1 < q
  val : ∀ b : k, b ≠ 0 → ∃ j : ℤ, ‖b‖ = q ^ j
  vol : ∀ j : ℤ, μ.real (closedBall 0 (q ^ j)) = q ^ j
  two : ‖(2 : k)‖ = 1
  cont : Continuous ψ
  triv : ∀ b : k, ‖b‖ ≤ 1 → ψ b = 1
  ntriv : ∃ b : k, ‖b‖ = q ∧ ψ b ≠ 1

omit [IsUltrametricDist k] [ProperSpace k] [BorelSpace k] [μ.IsAddHaarMeasure] in
lemma LF.step (h : LF μ q ψ) {x : k} {j : ℤ} (hx : q ^ j < ‖x‖) : q ^ (j + 1) ≤ ‖x‖ := by
  have q0 := zero_lt_one.trans h.hq
  obtain ⟨i, hi⟩ := h.val x (norm_pos_iff.1 ((zpow_pos q0 j).trans hx))
  rw [hi] at hx ⊢
  exact zpow_le_zpow_right₀ h.hq.le ((zpow_lt_zpow_iff_right₀ h.hq).1 hx)

end LocalFactorsTheory
end
section
open Set Polynomial
namespace LocalFactorsTheory

lemma pow_bd {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (U : A) {B M : ℝ} (hB : 0 ≤ B)
    (hM : 1 ≤ M) (L : List ℂ) : (∀ l ∈ L, ‖l‖ ≤ B ∧ ‖U - algebraMap ℂ A l‖ ≤ M * B) → ∀ V : A,
    V * (L.map fun l => U - algebraMap ℂ A l).prod = 0 → ∀ a : ℕ,
    ‖V * U ^ a‖ ≤ ‖V‖ * M ^ L.length * (1 + a) ^ L.length * B ^ a := by
  induction L with
  | nil => intro _ V h a; simp at h; simp [h]
  | cons l L ih =>
    intro hl V h a
    obtain ⟨h1, h2⟩ := hl l (by simp)
    have ih' := ih (fun l' h' => hl l' (by simp [h'])) (V * (U - algebraMap ℂ A l))
      (by simpa [mul_assoc] using h)
    have hM0 : 0 ≤ M := by linarith
    simp only [List.length_cons]
    set k := L.length
    induction a with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, one_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hM)
    | succ a iha =>
      have e : V * U ^ (a + 1) = V * (U - algebraMap ℂ A l) * U ^ a + l • (V * U ^ a) := by
        rw [Algebra.algebraMap_eq_smul_one, pow_succ']; simp [mul_sub, sub_mul, mul_assoc]
      have n1 : ‖V * (U - algebraMap ℂ A l)‖ ≤ ‖V‖ * (M * B) :=
        (norm_mul_le _ _).trans (by gcongr)
      have n2 : ((1 : ℝ) + a) ^ k ≤ (1 + (a + 1 : ℕ)) ^ k := by gcongr; omega
      rw [e]
      calc _ ≤ ‖V‖ * (M * B) * M ^ k * (1 + a) ^ k * B ^ a +
            B * (‖V‖ * M ^ (k + 1) * (1 + a) ^ (k + 1) * B ^ a) := by
            refine (norm_add_le _ _).trans (add_le_add ((ih' a).trans (by gcongr)) ?_)
            rw [norm_smul]; gcongr
        _ = ‖V‖ * M ^ (k + 1) * ((1 + a) ^ k * (1 + (a + 1 : ℕ))) * B ^ (a + 1) := by
            push_cast; ring
        _ ≤ _ := by rw [pow_succ ((1 : ℝ) + _)]; gcongr

open scoped Matrix.Norms.Operator in
theorem matBound : MatBound := by
  intro n D C b hb
  set M : ℝ := 1 + D * |C| / b
  refine ⟨(M ^ D) ^ n, D * n, fun U B hU hB hs a j k => ?_⟩
  have : Nonempty (Fin D) := ⟨j⟩
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have B0 : ∀ i, 0 ≤ B i := fun i => hb.le.trans (hB i).1
  have ent : ∀ V : Matrix (Fin D) (Fin D) ℂ, ‖V j k‖ ≤ ‖V‖ := fun V => by
    have : ‖V j k‖₊ ≤ ‖V‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact (Finset.single_le_sum (f := fun k => ‖V j k‖₊) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans (Finset.le_sup (f := fun i => ∑ j, ‖V i j‖₊) (Finset.mem_univ j))
    exact_mod_cast this
  have nU : ∀ i, ‖U i‖ ≤ D * |C| := fun i => by
    have : ‖U i‖₊ ≤ ⟨D * |C|, by positivity⟩ := by
      rw [Matrix.linfty_opNNNorm_def]
      refine Finset.sup_le fun j _ => ?_
      refine NNReal.coe_le_coe.1 ?_
      rw [NNReal.coe_sum]
      change _ ≤ D * |C|
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun k => ‖U i j k‖) |C|
        fun k _ => (hU i j k).trans (le_abs_self _)
    exact_mod_cast this
  have one : ∀ i, ‖U i ^ a i‖ ≤ M ^ D * (1 + ∑ i, (a i : ℝ)) ^ D * B i ^ a i := fun i => by
    have hc := (IsAlgClosed.splits (U i).charpoly).eq_prod_roots_of_monic (U i).charpoly_monic
    have len : (U i).charpoly.roots.toList.length = D := by
      rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]; simp
    have := pow_bd (U i) (B0 i) hM (U i).charpoly.roots.toList (fun l hl => by
      have h1 : ‖l‖ ≤ B i := by
        by_cases h0 : l = 0
        · simpa [h0] using B0 i
        · exact hs i l (Matrix.mem_spectrum_iff_isRoot_charpoly.2
            (isRoot_of_mem_roots (Multiset.mem_toList.1 hl))) h0
      refine ⟨h1, (norm_sub_le _ _).trans ?_⟩
      rw [norm_algebraMap']
      have : D * |C| / b * b ≤ D * |C| / b * B i := by gcongr; exact (hB i).1
      rw [div_mul_cancel₀ _ hb.ne'] at this
      simp only [M]; linarith [nU i]) 1 (by
        have h0 := Matrix.aeval_self_charpoly (U i)
        rw [hc, ← Multiset.coe_toList (U i).charpoly.roots, Multiset.map_coe, Multiset.prod_coe,
          map_list_prod, List.map_map] at h0
        rw [one_mul, ← h0]; congr 2; funext l; simp) (a i)
    rw [one_mul, norm_one, one_mul, len] at this
    refine this.trans ?_
    have := B0 i
    gcongr
    exact Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i)
  refine (ent _).trans ((List.norm_prod_le _).trans ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => one i).trans (le_of_eq ?_)
  simp [Finset.prod_mul_distrib, pow_mul, mul_pow]

lemma summable_pi' {v : ℤ → ℝ} (hv : Summable v) (h0 : ∀ k, 0 ≤ v k) (N : ℕ) :
    Summable fun μ : Fin N → ℤ => ∏ i, v (μ i) := by
  induction N with
  | zero => exact Summable.of_finite
  | succ N ih =>
    refine (Fin.consEquiv fun _ => ℤ).summable_iff.1 ?_
    simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using
      hv.mul_of_nonneg ih h0 fun μ => Finset.prod_nonneg fun i _ => h0 _

lemma one_add_sum_le {ι : Type} (S : Finset ι) (x : ι → ℝ) (h : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 + x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have := Finset.sum_nonneg fun j (_ : j ∈ S) => h j
    nlinarith [h i]

theorem coneSum : ConeSum := by
  intro n E c q η Y hq hη
  have q0 : 0 < q := by linarith
  set m : ℝ := (n + 1) * |(c : ℝ)|
  let v : ℤ → ℝ := fun k => q ^ (m * (Y + η)) * ((1 + |(k : ℝ)|) ^ E * (q ^ (-η)) ^ |(k : ℝ)|)
  have sn : Summable fun k : ℕ => (1 + (k : ℝ)) ^ E * (q ^ (-η)) ^ (k : ℝ) := by
    have r0 : 0 < q ^ (-η) := by positivity
    have := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one E (r := q ^ (-η))
      (by rw [Real.norm_eq_abs, abs_of_pos r0]; exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)))
    refine (this.mul_right (q ^ (-η))⁻¹).congr fun k => ?_
    rw [Real.rpow_natCast]; push_cast; field_simp; ring
  have sv : Summable v := Summable.mul_left _ (Summable.of_nat_of_neg (by simpa using sn) (by simpa using sn))
  refine ⟨_, summable_pi' sv (fun k => by positivity) (n + 1), fun μ h1 h2 y hy π => ?_⟩
  have low : ∀ i : Fin (n + 1), -(((n : ℝ) + 1 - i) * |(c : ℝ)|) ≤ μ i := fun i => by
    have := le_abs_self (c : ℝ)
    induction i using Fin.reverseInduction with
    | last => have : (-c : ℝ) ≤ μ (Fin.last n) := by exact_mod_cast h2
              simp; linarith
    | cast i ih =>
      have : (μ i.succ - c : ℝ) ≤ μ i.castSucc := by exact_mod_cast h1 i
      simp at ih ⊢; linarith
  have low' : ∀ i, -m ≤ μ i := fun i => by
    have := low i; have : 0 ≤ (i : ℝ) * |(c : ℝ)| := by positivity
    simp only [m]; linarith
  have m0 : 0 ≤ m := by positivity
  calc _ ≤ (∏ i, (q ^ (-μ i : ℝ)) ^ y (π i)) * (∏ i, (1 + |(μ i : ℝ)|)) ^ E := by
        gcongr; exact one_add_sum_le _ _ fun _ => abs_nonneg _
    _ = ∏ i, ((q ^ (-μ i : ℝ)) ^ y (π i) * (1 + |(μ i : ℝ)|) ^ E) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
        simp only [v]
        rw [mul_left_comm, mul_comm, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
        gcongr
        · exact hq.le
        obtain ⟨a1, a2⟩ := hy (π i)
        have := low' i
        rcases le_total 0 (μ i : ℝ) with h | h
        · rw [abs_of_nonneg h]; nlinarith [mul_nonneg m0 (show 0 ≤ Y + η by linarith)]
        · rw [abs_of_nonpos h]; nlinarith [mul_nonneg m0 (show 0 ≤ Y - y (π i) by linarith)]

end LocalFactorsTheory
end
