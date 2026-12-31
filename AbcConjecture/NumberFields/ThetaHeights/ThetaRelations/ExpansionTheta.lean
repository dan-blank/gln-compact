module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Expansion
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Moment
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Defs
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.SiegelLemmaRelation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex

variable {g M : ℕ}

private theorem momentExponent_diagIndex (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    AbcNumberFields.ThetaHeights.momentExponent M c n (diagIndex j) = AbcNumberFields.ThetaHeights.scaledIndex M c n j * AbcNumberFields.ThetaHeights.scaledIndex M c n j :=
  rfl

private theorem mul_self_scaledIndex_le (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    AbcNumberFields.ThetaHeights.scaledIndex M c n j * AbcNumberFields.ThetaHeights.scaledIndex M c n j ≤ exponentTrace (AbcNumberFields.ThetaHeights.momentExponent M c n) :=
  Finset.single_le_sum (f := fun i => AbcNumberFields.ThetaHeights.scaledIndex M c n i * AbcNumberFields.ThetaHeights.scaledIndex M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem hasSum_nullMoment (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M)
    (x : baseOpen g) :
    HasSum (fun n => AbcNumberFields.ThetaHeights.momentCoeff s M c n * seriesTerm M 0 (AbcNumberFields.ThetaHeights.momentExponent M c n) x.1) ((nullMoment s M c).1 x) ∧
      Summable fun n => ‖AbcNumberFields.ThetaHeights.momentCoeff s M c n * seriesTerm M 0 (AbcNumberFields.ThetaHeights.momentExponent M c n) x.1‖ := by
  have hs := summable_norm_thetaMoment s (τ := baseMatrix x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [AbcNumberFields.ThetaHeights.momentCoeff_mul_seriesTerm hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem levelRoot_zpow (hM : 0 < M) (e : ℤ) :
    levelRoot M ^ e = levelRoot M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : levelRoot M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [levelRoot, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : levelRoot M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem eq_of_mul_self_eq {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem card_filter_momentExponent_le (hM : 0 < M) (c : Characteristic g M) (S : Finset (Fin g → ℤ))
    (m : SiegelIndex g → ℤ) : (S.filter fun n => AbcNumberFields.ThetaHeights.momentExponent M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ AbcNumberFields.ThetaHeights.scaledIndex M c n j))
    (s := S.filter fun n => AbcNumberFields.ThetaHeights.momentExponent M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : AbcNumberFields.ThetaHeights.scaledIndex M c n j * AbcNumberFields.ThetaHeights.scaledIndex M c n j = AbcNumberFields.ThetaHeights.scaledIndex M c n' j * AbcNumberFields.ThetaHeights.scaledIndex M c n' j := by
      rw [← momentExponent_diagIndex, ← momentExponent_diagIndex, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := eq_of_mul_self_eq hsq hs
    simp only [AbcNumberFields.ThetaHeights.scaledIndex] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem intSeries_of_hasSum (hM : 0 < M) (c : Characteristic g M) {d K E : ℕ} {F : BaseRing g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * levelRoot M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((exponentTrace (AbcNumberFields.ThetaHeights.momentExponent M c n)).toNat + 1) ^ E)
    (hF : ∀ x : baseOpen g, HasSum (fun n => a n * seriesTerm M d (AbcNumberFields.ThetaHeights.momentExponent M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * seriesTerm M d (AbcNumberFields.ThetaHeights.momentExponent M c n) x.1‖)
    (hd : IsFormOfDegree d F) : IntSeries M d (2 ^ g * K) E F := by
  classical
  have hm := AbcNumberFields.ThetaHeights.isAdmissibleExponent_momentExponent M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ exponentTrace (AbcNumberFields.ThetaHeights.momentExponent M c n) ≤ B}.Finite :=
    fun D B => (AbcNumberFields.ThetaHeights.finite_momentExponent hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, AbcNumberFields.ThetaHeights.momentExponent M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [seriesCoeff_eq_tsum (d := fun _ => d) hM hm hfin hF]
  set S := (AbcNumberFields.ThetaHeights.finite_momentExponent hM c (exponentTrace m).toNat).toFinset.filter
    (fun n => AbcNumberFields.ThetaHeights.momentExponent M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ AbcNumberFields.ThetaHeights.momentExponent M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show exponentTrace (AbcNumberFields.ThetaHeights.momentExponent M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * levelRoot M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * levelRoot M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, levelRoot_zpow hM]
  · have hcard := card_filter_momentExponent_le hM c
      (AbcNumberFields.ThetaHeights.finite_momentExponent hM c (exponentTrace m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((exponentTrace m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((exponentTrace m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((exponentTrace m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem abs_scaledIndex_le (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    |AbcNumberFields.ThetaHeights.scaledIndex M c n j| ≤ ((exponentTrace (AbcNumberFields.ThetaHeights.momentExponent M c n)).toNat : ℤ) + 1 := by
  have h1 := mul_self_scaledIndex_le M c n j
  have h2 := Int.self_le_toNat (exponentTrace (AbcNumberFields.ThetaHeights.momentExponent M c n))
  have h3 : |AbcNumberFields.ThetaHeights.scaledIndex M c n j| ≤ AbcNumberFields.ThetaHeights.scaledIndex M c n j * AbcNumberFields.ThetaHeights.scaledIndex M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (AbcNumberFields.ThetaHeights.scaledIndex M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem intSeries_nullMoment_single (hM : 0 < M) (c : Characteristic g M) (j : Fin g) :
    IntSeries M 0 (2 ^ g * 1) 1 ((M : ℂ) • nullMoment {j} M c) := by
  refine intSeries_of_hasSum hM c (fun n => (M : ℂ) * AbcNumberFields.ThetaHeights.momentCoeff {j} M c n) (fun n => AbcNumberFields.ThetaHeights.scaledIndex M c n j)
    (fun n => 8 * ∑ i, AbcNumberFields.ThetaHeights.scaledIndex M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [AbcNumberFields.ThetaHeights.momentCoeff, monomialWeight, Multiset.map_singleton, Multiset.prod_singleton]
    rw [AbcNumberFields.ThetaHeights.scaledIndex_cast hM]
    ring
  · simpa using abs_scaledIndex_le c n j
  · obtain ⟨h1, h2⟩ := hasSum_nullMoment hM {j} c x
    have hv : ((M : ℂ) • nullMoment {j} M c).1 x = M * (nullMoment {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [hv]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * levelMoment {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem intSeries_thetaNull (hM : 0 < M) (c : Characteristic g M) : IntSeries M 1 (2 ^ g) 0 (thetaNull M c) := by
  have h := intSeries_of_hasSum (d := 1) (K := 1) (E := 0) (F := thetaNull M c) hM c (AbcNumberFields.ThetaHeights.momentCoeff 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, AbcNumberFields.ThetaHeights.scaledIndex M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [AbcNumberFields.ThetaHeights.momentCoeff, monomialWeight]) (fun n => by simp) (fun x => ?_)
    (isFormOfDegree_thetaNull M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := hasSum_nullMoment hM 0 c x
    have hv : (thetaNull M c).1 x = x.1 none * (nullMoment 0 M c).1 x := rfl
    have ht : ∀ n, AbcNumberFields.ThetaHeights.momentCoeff 0 M c n * seriesTerm M 1 (AbcNumberFields.ThetaHeights.momentExponent M c n) x.1 =
        x.1 none * (AbcNumberFields.ThetaHeights.momentCoeff 0 M c n * seriesTerm M 0 (AbcNumberFields.ThetaHeights.momentExponent M c n) x.1) := fun n => by
      simp only [seriesTerm, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [hv]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem intSeries_gradientForm (hM : 0 < M) (E : Fin g → Characteristic g M) :
    IntSeries M (g + 2) (gradientDetCoeffSize g) (gradientDetGrowthExponent g) (((M : ℂ) ^ g) • gradientForm M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (BaseRing g) := Matrix.of fun i j => nullMoment {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • gradientForm M E = baseScale g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have hdet : IntSeries M 0 (g.factorial * (2 ^ relDim g * (2 ^ g * 1)) ^ g) (g * (1 + relDim g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := intSeries_sum (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + relDim g)) (H := fun _ => (2 ^ relDim g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := intSeries_prod hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => intSeries_nullMoment_single hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, AbcNumberFields.ThetaHeights.Relations.card_siegelIndex_eq] at hp
      have hz := hp.zsmul (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have hprod := ((intSeries_baseScale (g := g) hM).pow hM (g + 2)).mul hM hdet
  rw [AbcNumberFields.ThetaHeights.Relations.card_siegelIndex_eq] at hprod
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at hprod
  rw [heq]
  refine hprod.mono ?_ ?_
  · rw [gradientDetCoeffSize]
    have h1 : 2 ^ relDim g * (2 ^ relDim g * 1) ^ (g + 2) * (g.factorial * (2 ^ relDim g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (relDim g + relDim g * (g + 2) + (relDim g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [gradientDetGrowthExponent]
    nlinarith [Nat.zero_le (g * relDim g)]

end AbcNumberFields.ThetaHeights.Relations
