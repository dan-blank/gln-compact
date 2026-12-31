import ForMathlib.Computability.ComputablePredicates

namespace ComputabilityAndHeights.LogHeightIntegral

open Height NumberField AdmissibleAbsValues

section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit [Fintype ι] in
theorem prod_inf (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

theorem prod_emb [Algebra K M] (g : (K →+* ℂ) → ℝ) :
    ∏ φ : M →+* ℂ, g (φ.comp (algebraMap K M)) = (∏ ψ : K →+* ℂ, g ψ) ^ Module.finrank K M := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ fun φ : M →+* ℂ => φ.comp (algebraMap K M),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl fun φ hφ => congrArg g (Finset.mem_filter.mp hφ).2, Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K M ℂ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { φ.1 with commutes' := fun r => DFunLike.congr_fun φ.2 r }
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext φ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem height_int {x : ι → 𝓞 K} (hx : x ≠ 0) :
    mulHeight (fun i => (x i : K)) * (Ideal.span (Set.range x)).absNorm =
      ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  have hx' : (fun i => (x i : K)) ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h i)
  rw [NumberField.mulHeight_eq hx', prod_inf, mul_assoc, mul_comm _ (_ : ℝ),
    mul_comm (finprod _), absNorm_mul_finprod_finitePlace_eq_one hx, one_mul]

theorem mul_map [Algebra K M] (z : ι → K) :
    mulHeight (fun i => algebraMap K M (z i)) = mulHeight z ^ Module.finrank K M := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using mulHeight_zero
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) z
  choose x hx' using hb
  have b0 : ((b : 𝓞 K) : K) ≠ 0 := by simpa using nonZeroDivisors.coe_ne_zero b
  have ex : (fun i => (x i : K)) = ((b : 𝓞 K) : K) • z := funext fun i => hx' i
  have hx : x ≠ 0 := fun h => smul_ne_zero b0 hz (by rw [← ex, h]; rfl)
  let y : ι → 𝓞 M := fun i => algebraMap (𝓞 K) (𝓞 M) (x i)
  have hy : y ≠ 0 := fun h => hx (funext fun i => FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
    ((congrFun h i).trans (map_zero _).symm))
  have ey : (fun i => (y i : M)) = algebraMap K M (b : 𝓞 K) • fun i => algebraMap K M (z i) :=
    funext fun i => (congrArg (algebraMap K M) (congrFun ex i)).trans (map_mul _ _ _)
  have h1 := height_int hx
  have h2 := height_int hy
  have e : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map (algebraMap (𝓞 K) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M, ey,
    mulHeight_smul_eq_mulHeight _ (by simpa using b0)] at h2
  rw [ex, mulHeight_smul_eq_mulHeight _ b0] at h1
  have h3 := prod_emb (M := M) fun ψ : K →+* ℂ => ⨆ i, ‖ψ (x i)‖
  have n0 : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    exact fun h => hx (funext fun i => h _ ⟨i, rfl⟩)
  refine mul_right_cancel₀ (pow_ne_zero (Module.finrank K M) n0) ?_
  rw [← mul_pow, h1, ← h3, ← Nat.cast_pow, h2]
  rfl

theorem log_map (f : K →+* M) (z : ι → K) : logHeight (fun i => f (z i)) / Module.finrank ℚ M =
    logHeight z / Module.finrank ℚ K := by
  let _ : Algebra K M := f.toAlgebra
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h2 : (Module.finrank ℚ M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [div_eq_div_iff h2 h1, ← Module.finrank_mul_finrank ℚ K M, logHeight_eq_log_mulHeight,
    logHeight_eq_log_mulHeight, show (fun i => f (z i)) = fun i => algebraMap K M (z i) from rfl,
    mul_map, Real.log_pow]
  push_cast
  ring

theorem loc_le {x : ι → K} {y : κ → K} (hy : y ≠ 0) {N : ℝ} (hN : 1 ≤ N)
    (h₁ : ∀ (v : AbsoluteValue K ℝ) i, v (x i) ≤ N * ⨆ j, v (y j))
    (h₂ : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ i, v (x i) ≤ ⨆ j, v (y j)) :
    logHeight x ≤ Module.finrank ℚ K * Real.log N + logHeight y := by
  have N0 : 0 < N := zero_lt_one.trans_le hN
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)) (logHeight_nonneg _)
  have : Nonempty ι := (Function.ne_iff.1 hx).nonempty
  rw [← Real.log_pow, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (by positivity) (mulHeight_ne_zero _), ← totalWeight_eq_finrank]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hy, ← mul_assoc]
  refine mul_le_mul ?_ (finprod_le_finprod₀ (by fun_prop (disch := assumption))
    (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (by fun_prop (disch := assumption))
    fun v => ciSup_le (h₂ _ (isNonarchimedean _ v.2)))
    (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (mul_nonneg (by positivity)
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _))
  rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
    fun v _ => ciSup_le (h₁ v)

end

end ComputabilityAndHeights.LogHeightIntegral
