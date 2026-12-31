import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TwistedAction

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem g5_cases {h : ℕ} (w : nonemptyWordLe h 2) :
    (∃ x, w = wordOfLetter x) ∨ ∃ x y, w = wordOfPair x y := by
  rcases w with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩, hl1, hl2⟩
  · simp at hl1
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨a, b, rfl⟩
  · simp at hl2

theorem g5_w1_inj {h : ℕ} {x y : Fin h} : wordOfLetter x = wordOfLetter y ↔ x = y := by
  simp [wordOfLetter, Subtype.ext_iff]

theorem g5_w2_inj {h : ℕ} {a b c d : Fin h} :
    wordOfPair a b = wordOfPair c d ↔ a = c ∧ b = d := by
  simp [wordOfPair, Subtype.ext_iff]

theorem g5_w12 {h : ℕ} (x a b : Fin h) : wordOfLetter x ≠ wordOfPair a b := by
  simp [wordOfLetter, wordOfPair, Subtype.ext_iff]

theorem g5_m1 {V : Type} [Group V] {h : ℕ} {μ : V → List (Fin h) → ℤ_[p]}
    (h0 : ∀ v, μ v [] = 1) (hm : ∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) (u v : V) (a : Fin h) :
    μ (u * v) [a] = μ u [a] + μ v [a] := by
  rw [hm]
  simp [wordSeriesMul, Finset.sum_range_succ, h0]
  ring

theorem g5_m2 {V : Type} [Group V] {h : ℕ} {μ : V → List (Fin h) → ℤ_[p]}
    (h0 : ∀ v, μ v [] = 1) (hm : ∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) (u v : V)
    (a b : Fin h) : μ (u * v) [a, b] = μ u [a, b] + μ u [a] * μ v [b] + μ v [a, b] := by
  rw [hm]
  simp [wordSeriesMul, Finset.sum_range_succ, h0]
  ring

theorem g5_w21 {h : ℕ} (x a b : Fin h) : wordOfPair a b ≠ wordOfLetter x := fun h' =>
  g5_w12 x a b h'.symm

def stuffleMatrix {h : ℕ} : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p] := fun w w' =>
  match w.1 with
  | [a, b] => (if w' = wordOfPair a b then 1 else 0) + (if w' = wordOfPair b a then 1 else 0) +
      (if a = b ∧ w' = wordOfLetter a then 1 else 0)
  | _ => 0

theorem stuffleMatrix_w1 {h : ℕ} (x : Fin h) (w' : nonemptyWordLe h 2) :
    (stuffleMatrix (p := p)) (wordOfLetter x) w' = 0 := rfl

theorem stuffleMatrix_w2 {h : ℕ} (a b : Fin h) (w' : nonemptyWordLe h 2) :
    (stuffleMatrix (p := p)) (wordOfPair a b) w' = (if w' = wordOfPair a b then 1 else 0) +
      (if w' = wordOfPair b a then 1 else 0) + (if a = b ∧ w' = wordOfLetter a then 1 else 0) := rfl

theorem stuffleMatrix_col1 {h : ℕ} (w' : nonemptyWordLe h 2) (j : Fin h) :
    (stuffleMatrix (p := p)) w' (wordOfLetter j) = if w' = wordOfPair j j then 1 else 0 := by
  rcases g5_cases w' with ⟨x, rfl⟩ | ⟨a, b, rfl⟩
  · rw [stuffleMatrix_w1, if_neg (g5_w12 _ _ _)]
  · rw [stuffleMatrix_w2]
    simp only [g5_w12, g5_w1_inj, g5_w2_inj, if_false, zero_add]
    by_cases h1 : a = j <;> by_cases h2 : b = j <;> simp_all [eq_comm]

theorem stuffleMatrix_col2 {h : ℕ} (w' : nonemptyWordLe h 2) (m j : Fin h) :
    (stuffleMatrix (p := p)) w' (wordOfPair m j) =
      (if w' = wordOfPair m j then 1 else 0) + (if w' = wordOfPair j m then 1 else 0) := by
  rcases g5_cases w' with ⟨x, rfl⟩ | ⟨a, b, rfl⟩
  · rw [stuffleMatrix_w1, if_neg (g5_w12 _ _ _), if_neg (g5_w12 _ _ _)]
    simp
  · rw [stuffleMatrix_w2]
    simp only [g5_w21, g5_w2_inj, and_false, if_false, add_zero]
    by_cases h1 : a = m <;> by_cases h2 : b = j <;> by_cases h3 : a = j <;>
      by_cases h4 : b = m <;> simp_all [eq_comm]

theorem stuffleMatrix_mul_apply {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p]) (a b : Fin h)
    (w'' : nonemptyWordLe h 2) :
    (stuffleMatrix (p := p) (h := h) * M) (wordOfPair a b) w'' = M (wordOfPair a b) w'' + M (wordOfPair b a) w'' +
      (if a = b then M (wordOfLetter a) w'' else 0) := by
  rw [Matrix.mul_apply]
  simp only [stuffleMatrix_w2, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]

theorem g5_Q0 {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p]) (x : Fin h)
    (w'' : nonemptyWordLe h 2) : (stuffleMatrix (p := p) (h := h) * M) (wordOfLetter x) w'' = 0 := by
  rw [Matrix.mul_apply]
  simp [stuffleMatrix_w1]

theorem g5_mulQ1 {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p])
    (w : nonemptyWordLe h 2) (j : Fin h) : (M * stuffleMatrix (p := p) (h := h)) w (wordOfLetter j) = M w (wordOfPair j j) := by
  rw [Matrix.mul_apply]
  simp only [stuffleMatrix_col1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem g5_mulQ2 {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p])
    (w : nonemptyWordLe h 2) (m j : Fin h) :
    (M * stuffleMatrix (p := p) (h := h)) w (wordOfPair m j) = M w (wordOfPair m j) + M w (wordOfPair j m) := by
  rw [Matrix.mul_apply]
  simp only [stuffleMatrix_col2, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem g5_smul_nat (σ : padicInertiaSubgroup p) (n : ℕ) : σ • (n : ℂ_[p]) = n := by
  have := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ (n : ℤ_[p])
  simpa only [map_natCast] using this

theorem stuffleMatrix_nat {h : ℕ} (w w' : nonemptyWordLe h 2) :
    ∃ n : ℕ, (stuffleMatrix (p := p)) w w' = n := by
  rcases g5_cases w with ⟨x, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨0, by rw [stuffleMatrix_w1, Nat.cast_zero]⟩
  · refine ⟨(if w' = wordOfPair a b then 1 else 0) + (if w' = wordOfPair b a then 1 else 0) +
      (if a = b ∧ w' = wordOfLetter a then 1 else 0), ?_⟩
    rw [stuffleMatrix_w2]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem stuffleMatrix_fix {h : ℕ} (σ : padicInertiaSubgroup p) (w w' : nonemptyWordLe h 2) :
    σ • (stuffleMatrix (p := p)) w w' = stuffleMatrix w w' := by
  obtain ⟨n, hn⟩ := stuffleMatrix_nat (p := p) w w'
  rw [hn, g5_smul_nat]

section Deriv

theorem g5_vnorm_nonneg {I : Type} (x : I → ℂ_[p]) : 0 ≤ vectorSupNorm p x :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem g5_le_vnorm {I : Type} [Finite I] (x : I → ℂ_[p]) (i : I) :
    ‖x i‖ ≤ vectorSupNorm p x := by
  unfold vectorSupNorm
  exact le_ciSup (f := fun i => ‖x i‖) (Set.finite_range (fun i => ‖x i‖)).bddAbove i

theorem g5_vnorm_mulVec {I : Type} [Fintype I] (M : Matrix I I ℂ_[p]) (x : I → ℂ_[p]) :
    vectorSupNorm p (M.mulVec x) ≤ (∑ i, ∑ j, ‖M i j‖) * vectorSupNorm p x := by
  have hC : 0 ≤ ∑ i, ∑ j, ‖M i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  unfold vectorSupNorm
  refine Real.iSup_le (fun i => ?_) (mul_nonneg hC (g5_vnorm_nonneg x))
  calc ‖M.mulVec x i‖ = ‖∑ j, M i j * x j‖ := rfl
    _ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖M i j‖ * vectorSupNorm p x := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g5_le_vnorm x j) (norm_nonneg _)
    _ = (∑ j, ‖M i j‖) * vectorSupNorm p x := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, ‖M i j‖) * vectorSupNorm p x := by
        refine mul_le_mul_of_nonneg_right ?_ (g5_vnorm_nonneg x)
        exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem g5_app {I : Type} [Fintype I] (M : I → I → ℂ_[p]) (v : I → ℂ_[p]) :
    infiniteMatrixMulVec p M v = (Matrix.of M).mulVec v := by
  funext i
  simp [infiniteMatrixMulVec, Matrix.mulVec, dotProduct, tsum_fintype]

theorem g5_rho {I : Type} [Fintype I] (Vm : padicInertiaSubgroup p → I → I → ℂ_[p]) (σ : padicInertiaSubgroup p)
    (v : I → ℂ_[p]) :
    semilinearMatrixAction p Vm σ v = (Matrix.of (Vm σ)).mulVec (fun j => σ • v j) := by
  funext i
  simp [semilinearMatrixAction, Matrix.mulVec, dotProduct, tsum_fintype]

theorem commute_senDerivMatrix_of_commute_action {I : Type} [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p))
    (Vm : padicInertiaSubgroup p → I → I → ℂ_[p]) (Θ : I → I → ℂ_[p]) (Q : Matrix I I ℂ_[p])
    (hQf : ∀ σ : padicInertiaSubgroup p, ∀ i j, σ • Q i j = Q i j)
    (hQV : ∀ σ ∈ H, Q * Matrix.of (Vm σ) = Matrix.of (Vm σ) * Q)
    (hΘ : isSenDerivMatrix p H Vm Θ) : Q * Matrix.of Θ = Matrix.of Θ * Q := by
  have hC0 : ∀ x : I → ℂ_[p], tendstoZeroCofinite p x := fun x => by
    simp [tendstoZeroCofinite, Filter.cofinite_eq_bot]
  have hQs : ∀ (σ : padicInertiaSubgroup p) (v : I → ℂ_[p]),
      (fun j => σ • (Q.mulVec v) j) = Q.mulVec (fun j => σ • v j) := by
    intro σ v
    funext i
    simp only [Matrix.mulVec, dotProduct, AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_finset_sum, AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_mul₂,
      hQf]
  have hrQ : ∀ σ ∈ H, ∀ v, semilinearMatrixAction p Vm σ (Q.mulVec v) = Q.mulVec (semilinearMatrixAction p Vm σ v) := by
    intro σ hσ v
    rw [g5_rho, g5_rho, hQs, Matrix.mulVec_mulVec, ← hQV σ hσ, ← Matrix.mulVec_mulVec]
  have hdiff : ∀ v w, hasSenDerivAt p H Vm v w → hasSenDerivAt p H Vm (Q.mulVec v) (Q.mulVec w) := by
    rintro v w ⟨-, Hv, hHvo, hHvH, hfix, hlim⟩
    refine ⟨hC0 _, Hv, hHvo, hHvH, fun σ hσ hχ => ?_, ?_⟩
    · rw [hrQ σ (hHvH hσ), hfix σ hσ hχ]
    · set C := ∑ i, ∑ j, ‖Q i j‖
      have hlim' := hlim.const_mul C
      rw [mul_zero] at hlim'
      refine squeeze_zero' (Eventually.of_forall fun σ => g5_vnorm_nonneg _) ?_ hlim'
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have e : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
          (semilinearMatrixAction p Vm σ (Q.mulVec v) i - Q.mulVec v i) - Q.mulVec w i) =
          Q.mulVec (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p Vm σ v i - v i) - w i) := by
        rw [hrQ σ (hHvH hσ.1)]
        funext i
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl <;>
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact g5_vnorm_mulVec Q _
  have hone : ∀ v w, hasSenDerivAt p H Vm v w →
      (Matrix.of Θ).mulVec (Q.mulVec v) = Q.mulVec ((Matrix.of Θ).mulVec v) := by
    intro v w hD
    have h1 := hΘ.1 v w (hC0 v) hD
    have h2 := hΘ.1 (Q.mulVec v) (Q.mulVec w) (hC0 _) (hdiff v w hD)
    rw [g5_app] at h1 h2
    rw [← h2, h1]
  set N := Matrix.of Θ * Q - Q * Matrix.of Θ with hN
  have hNd : ∀ u, (∃ w, hasSenDerivAt p H Vm u w) → N.mulVec u = 0 := by
    rintro u ⟨w, hD⟩
    rw [hN, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hone u w hD,
      sub_self]
  have hNv : ∀ v, N.mulVec v = 0 := by
    intro v
    set CN := ∑ i, ∑ j, ‖N i j‖
    have hCN : 0 ≤ CN := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have hle : vectorSupNorm p (N.mulVec v) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, a, u, hu, hvu⟩ := hΘ.2 v (hC0 v) (ε / (CN + 1)) (by positivity)
      have hs : N.mulVec (∑ l, a l • u l) = 0 := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.mulVec_smul, hNd (u l) (hu l).2, smul_zero]
      have e : N.mulVec v = N.mulVec (v - ∑ l, a l • u l) := by
        rw [Matrix.mulVec_sub, hs, sub_zero]
      rw [e, zero_add]
      calc vectorSupNorm p (N.mulVec (v - ∑ l, a l • u l))
          ≤ CN * vectorSupNorm p (v - ∑ l, a l • u l) := g5_vnorm_mulVec N _
        _ ≤ CN * (ε / (CN + 1)) := mul_le_mul_of_nonneg_left hvu.le hCN
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    funext i
    have := (g5_le_vnorm (N.mulVec v) i).trans hle
    exact norm_le_zero_iff.mp this
  have hN0 : N = 0 := by
    ext i j
    have := congrFun (hNv (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  rw [hN, sub_eq_zero] at hN0
  exact hN0.symm

end Deriv

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
