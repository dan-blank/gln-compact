import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.ActionCommutes
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.EulerOperator
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SpectralNormBound
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundedDerivations

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultivariableSenOperator.Leaf
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Gen

variable (S : W4Base p Cp G)

theorem mono_inv_pow_smul_mem_A_top {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (n : ℕ) :
    S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨_, inv_pow_smul_mem_lat S ha n, 1, one_mem _, rfl⟩

theorem mono_inv_pow_smul_pow_eq_mono_pow_smul (a : padicRationalSpace p S.h) (n c : ℕ) :
    S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 ^ (p ^ (n + c)) = S.mono ((p : ℚ_[p]) ^ c • a) 1 := by
  rw [mono_one_pow_eq_mono_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul]
  congr 2
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  rw [pow_add]
  field_simp

theorem snorm_mono_pow_sub_one_lt_of_smul_mem_T (n c : ℕ) (a : padicRationalSpace p S.h) (hT : (p : ℚ_[p]) ^ c • a ∈ S.T) :
    S.snorm (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 ^ (p ^ (n + c)) - 1) < expConvergenceRadius p := by
  set t := (p : ℚ_[p]) ^ c • a
  have hsmall : ∀ j, S.rad j * ‖S.lin t j‖ < expConvergenceRadius p :=
    (aedeca_mem_small S).1 ((mem_smallSubgroup_iff_mem_small S).2 hT)
  have hE : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ :=
    w_exp_mem (S := S) _ (fun _ => Subfield.mem_top _) hsmall
  have e : S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 ^ (p ^ (n + c)) - 1 =
      S.mono 0 (S.expLin (S.lin t) - 1) := by
    rw [mono_inv_pow_smul_pow_eq_mono_pow_smul, mono_one_eq_mono_zero_expLin S hT, ← mono_zero_one S]
    simp only [W4Base.mono, ← map_sub, AddMonoidAlgebra.single_sub]
  rw [e]
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun j => S.rad j * ‖S.lin t j‖
  have hg := w_exp_sub_one (S := S) (S.lin t) hsmall i0 hi0
  have h1 := snorm_sum_mono_le S {0} (fun _ => S.expLin (S.lin t) - 1)
    (fun _ _ => sub_mem hE (one_mem _)) (M := S.gauss (S.expLin (S.lin t) - 1))
    (by rw [hg]; exact mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _)) (fun _ _ => le_rfl)
  rw [Finset.sum_singleton] at h1
  exact lt_of_le_of_lt h1 (by rw [hg]; exact hsmall i0)

theorem snorm_mono_pow_sub_one_lt_rpow_inv (n c : ℕ) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0)
    (hT : (p : ℚ_[p]) ^ c • a ∈ S.T) :
    ∀ j, j ≤ n + c → S.snorm (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 ^ (p ^ (n + c - j)) - 1) <
      expConvergenceRadius p ^ (((p : ℝ) ^ j)⁻¹) := by
  have hom0 : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hom1 : expConvergenceRadius p < 1 := expConvergenceRadius_lt_one
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hZ : S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 ∈ tateRepresentableSubring S :=
    A_le_R0 S n (mono_inv_pow_smul_mem_A_top S ha n)
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero, pow_zero, inv_one, Real.rpow_one]
    exact snorm_mono_pow_sub_one_lt_of_smul_mem_T S n c a hT
  | succ j ih =>
    intro hj
    have hIH := ih (by omega)
    set Z := S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1
    set b := p ^ (n + c - (j + 1))
    have hy : Z ^ b - 1 ∈ tateRepresentableSubring S := sub_mem (pow_mem hZ _) (one_mem _)
    have hpow : (1 + (Z ^ b - 1)) ^ p - 1 = Z ^ (p ^ (n + c - j)) - 1 := by
      rw [add_sub_cancel, ← pow_mul]
      congr 2
      rw [show n + c - j = (n + c - (j + 1)) + 1 by omega, pow_succ]
    have hexp_lt : ((p : ℝ) ^ (j + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by omega))
    have ht : expConvergenceRadius p < expConvergenceRadius p ^ (((p : ℝ) ^ (j + 1))⁻¹) := by
      conv_lhs => rw [← Real.rpow_one (expConvergenceRadius p)]
      exact Real.rpow_lt_rpow_of_exponent_gt hom0 hom1 hexp_lt
    refine snorm_lt_of_snorm_one_add_pow_sub_one_lt S hy ht ?_
    rw [hpow, ← Real.rpow_mul_natCast hom0.le]
    have : ((p : ℝ) ^ (j + 1))⁻¹ * (p : ℝ) = ((p : ℝ) ^ j)⁻¹ := by
      rw [pow_succ]; field_simp
    rw [this]
    exact hIH

theorem snorm_mono_sub_one_lt_levelRadius_of_mem_T (n c : ℕ) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0)
    (hT : (p : ℚ_[p]) ^ c • a ∈ S.T) :
    S.snorm (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 - 1) < levelRadius p (n + c) := by
  have h := snorm_mono_pow_sub_one_lt_rpow_inv S n c ha hT (n + c) le_rfl
  rw [Nat.sub_self, pow_zero, pow_one] at h
  exact lt_of_lt_of_le h (expConvergenceRadius_rpow_le_levelRadius (n + c))

theorem exists_forall_pow_smul_mem_T {m : ℕ} (v : Fin m → padicRationalSpace p S.h) :
    ∃ c : ℕ, ∀ i, (p : ℚ_[p]) ^ c • v i ∈ S.T := by
  set M : ℝ := ∑ i, ∑ j, S.rad j * ‖S.lin (v i) j‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq : 0 < expConvergenceRadius p / (M + 1) := div_pos componentDecomposition_lemma1 (by linarith)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hq (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨c, fun i => ?_⟩
  apply (mem_smallSubgroup_iff_mem_small S).1
  rw [aedeca_mem_small]
  intro j
  have e : (p : ℚ_[p]) ^ c • v i = (p ^ c : ℕ) • v i := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]; push_cast; rfl
  rw [e, base_lin_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow,
    S.norm_p]
  have hle : S.rad j * ‖S.lin (v i) j‖ ≤ M := by
    rw [hM]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => S.rad j * ‖S.lin (v i) j‖)
      (fun j _ => mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) (Finset.mem_univ j)
  have hpc : 0 ≤ (p : ℝ)⁻¹ ^ c := by positivity
  calc S.rad j * ((p : ℝ)⁻¹ ^ c * ‖S.lin (v i) j‖)
      = (p : ℝ)⁻¹ ^ c * (S.rad j * ‖S.lin (v i) j‖) := by ring
    _ ≤ (p : ℝ)⁻¹ ^ c * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hpc
    _ < expConvergenceRadius p / (M + 1) * (M + 1) := mul_lt_mul_of_pos_right hc (by linarith)
    _ = expConvergenceRadius p := div_mul_cancel₀ _ (by linarith)

theorem snorm_prod_pow_le_prod_pow_and_mem {ι : Type*} (y : ι → S.Ainf) (hy : ∀ i, y i ∈ tateRepresentableSubring S) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hyρ : ∀ i, S.snorm (y i) ≤ ρ) (k : ι → ℕ) (s : Finset ι) :
    S.snorm (∏ i ∈ s, y i ^ k i) ≤ ∏ i ∈ s, ρ ^ k i ∧ (∏ i ∈ s, y i ^ k i) ∈ tateRepresentableSubring S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact ⟨(tate_snorm_le_qnorm S 1).trans (qnorm_one_le S), one_mem _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa : y a ^ k a ∈ tateRepresentableSubring S := pow_mem (hy a) _
    have hsa : S.snorm (y a ^ k a) ≤ ρ ^ k a := by
      rcases Nat.eq_zero_or_pos (k a) with hk | hk
      · rw [hk, pow_zero, pow_zero]
        exact (tate_snorm_le_qnorm S 1).trans (qnorm_one_le S)
      · rw [snorm_pow S (hy a) hk]
        exact pow_le_pow_left₀ (snorm_nonneg S _) (hyρ a) _
    refine ⟨(snorm_mul_le S hpa ih.2).trans ?_, mul_mem hpa ih.2⟩
    exact mul_le_mul hsa ih.1 (snorm_nonneg S _) (pow_nonneg hρ _)

end Gen

theorem rho_tendsto_one : Tendsto (fun m : ℕ => torsionPointRadius p m) atTop (𝓝 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hA : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1 : Tendsto (fun m : ℕ => (p : ℝ) ^ (m + 1) * ((p : ℝ) - 1)) atTop atTop :=
    Tendsto.atTop_mul_const hA ((tendsto_pow_atTop_atTop_of_one_lt hp1).comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun m : ℕ => -(1 : ℝ) / ((p : ℝ) ^ (m + 1) * ((p : ℝ) - 1))) atTop (𝓝 0) := by
    have := h1.inv_tendsto_atTop
    have h3 := this.neg
    simp only [neg_zero] at h3
    refine h3.congr fun m => ?_
    simp [div_eq_mul_inv]
  have hc : ContinuousAt (fun x : ℝ => (p : ℝ) ^ x) 0 :=
    Real.continuousAt_const_rpow (by positivity)
  have := hc.tendsto.comp h2
  simp only [Real.rpow_zero] at this
  refine this.congr fun m => ?_
  simp [torsionPointRadius, Function.comp]

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem monomial_eq_C_mul_prod_pow {h : ℕ} (I : Fin h →₀ ℕ) (a : ℂ_[p]) :
    (monomial I a : padicComplexPowerSeries p h) = C a * ∏ i, X i ^ I i := by
  classical
  have key : ∀ s : Finset (Fin h), (∏ i ∈ s, (X i : padicComplexPowerSeries p h) ^ I i) =
      monomial (∑ i ∈ s, Finsupp.single i (I i)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C_apply]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, X_pow_eq, monomial_mul_monomial, one_mul]
  rw [key, Finsupp.univ_sum_single, ← MvPowerSeries.monomial_zero_eq_C_apply, monomial_mul_monomial,
    zero_add, mul_one]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
