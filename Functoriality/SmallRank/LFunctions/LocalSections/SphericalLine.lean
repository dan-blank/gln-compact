import Functoriality.SmallRank.LFunctions.LocalSections.HolomorphicSections
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {Λ : 𝔣.Lam} {b0 : ℝ}

theorem card_pairs (n : ℕ) : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]
theorem poly_le (μ : Fin n → ℤ) (h : Antitone μ) : ∏ i, ∏ j ∈ Finset.Ioi i, (1 + (μ i : ℝ) - μ j) ≤
    (1 + ∑ i, |(μ i : ℝ)|) ^ (n * (n - 1) / 2) := by
  have p : ∀ i, ∀ j ∈ Finset.Ioi i, 0 ≤ 1 + (μ i : ℝ) - μ j := fun i j hj => by
    have : (μ j : ℝ) ≤ μ i := by exact_mod_cast h (Finset.mem_Ioi.1 hj).le
    linarith
  rw [← card_pairs, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (p i)) fun i _ => ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (p i) fun j hj => ?_
  have : ∑ a ∈ {i, j}, |(μ a : ℝ)| ≤ ∑ i, |(μ i : ℝ)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
  rw [Finset.sum_pair (Finset.mem_Ioi.1 hj).ne] at this
  linarith [le_abs_self (μ i : ℝ), neg_abs_le (μ j : ℝ)]
theorem WBd_of_isCasselmanShalika (hB : InSchurBd n) {y : Fin n → ℂ} {W} (h : IsCasselmanShalika ψ y W) (x : Fin n → ℝ)
    (hy : ∀ i, ‖y i‖ = qv v ^ (-x i)) (hx : ∀ i, |x i| ≤ b0) : WhittakerSupportBound₂ v b0 1 0 (n * (n - 1) / 2) W := by
  intro μ k hk
  have e := h 1 μ k hk UniT.one
  have q := residueCard_pos₃ v
  have d := δnh_pos (v := v) μ
  simp only [one_mul, Units.val_one, superdiagonalSum_one, AddChar.map_zero_eq_one, Circle.coe_one] at e
  rw [e]
  split_ifs with a
  · refine ⟨fun _ i j e => by simpa using a (show i ≤ j by rw [Fin.le_def]; omega), ?_⟩
    obtain ⟨π, hπ⟩ := hB μ y a fun i => norm_pos_iff.1 (by rw [hy]; positivity)
    have e1 : ∏ i, ‖y (π i)‖ ^ μ i = qv v ^ (-∑ i, μ i * x (π i)) := by
      rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos q]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hy, ← Real.rpow_intCast, ← Real.rpow_mul q.le]; congr 1; ring
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg d.le, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hπ.trans ?_) d.le
    rw [e1, mul_comm]
    exact mul_le_mul (exp_le μ _ fun i => hx _) (poly_le μ a) (Finset.prod_nonneg fun i _ =>
      Finset.prod_nonneg fun j hj => by
        have : (μ j : ℝ) ≤ μ i := by exact_mod_cast a (Finset.mem_Ioi.1 hj).le
        linarith) (by positivity)
  · exact ⟨fun h => (h rfl).elim, by rw [norm_zero]; positivity⟩
theorem near_prod {ι : Type} (s : Finset ι) (u : ι → ℂ) {C ε : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (h : ∀ i ∈ s, ‖u i - 1‖ ≤ C * ε) : ‖∏ i ∈ s, u i - 1‖ ≤ ((1 + C) ^ s.card - 1) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self _ _)
    have K : 0 ≤ (1 + C) ^ s.card - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    set P := ∏ i ∈ s, u i
    set k := (1 + C) ^ s.card
    have e : u a * P - 1 = (u a - 1) * (P - 1) + (u a - 1) + (P - 1) := by ring
    have h4 : ‖(u a - 1) * (P - 1)‖ ≤ C * ε * ((k - 1) * 1) := by
      rw [norm_mul]
      exact mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h1 K)) (norm_nonneg _) (by positivity)
    rw [e]
    refine (norm_add₃_le).trans ?_
    nlinarith
theorem norm_y {χ : 𝔣.Z} (hχ : ∀ i, ‖χ i‖ = 1) (z : 𝔣.Z) (i) :
    ‖𝔣.y χ z i‖ = qv v ^ (-(z (𝔣.β.blk i)).re) := by
  rw [Fam.y, norm_mul, hχ, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Complex.neg_re]
theorem y_diff (χ z : 𝔣.Z) (i) : Differentiable ℂ fun s => 𝔣.y χ (fun i => z i + s) i := by
  have : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  exact (Differentiable.const_cpow (by fun_prop) (Or.inl this)).const_mul _
theorem cs_ne {χ : 𝔣.Z} (hχ : ∀ i, ‖χ i‖ = 1) {z : 𝔣.Z} (hz : Antitone fun i => (z i).re) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (1 - 𝔣.y χ z i / 𝔣.y χ z j / (qv v : ℂ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj h => ?_
  have q := one_lt_residueCard₇ v
  have e := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_div, norm_div, norm_y hχ, norm_y hχ, Complex.norm_real, Real.norm_of_nonneg (residueCard_pos₃ v).le,
    ← Real.rpow_sub (residueCard_pos₃ v), eq_div_iff (residueCard_ne_zero₄ v), one_mul] at e
  have := Real.rpow_le_one_of_one_le_of_nonpos q.le (z := -(z (𝔣.β.blk i)).re - -(z (𝔣.β.blk j)).re)
    (by linarith [hz (𝔣.β.mono (Finset.mem_Ioi.1 hj).le)])
  linarith
end SymplecticTransfer.LF
