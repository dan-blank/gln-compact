import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.PolynomialHeightBounds

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K] [NumberField K]

lemma inf_int (v : InfinitePlace K) (a : ℤ) : v (a : K) = |(a : ℝ)| := by
  rw [InfinitePlace.map_intCast, Int.norm_eq_abs]

lemma fin_int_le (v : FinitePlace K) (a : ℤ) : v (a : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v) (by simp) (by simp) (fun a => by simp) (fun x y => v.add_le x y)

lemma finprod_int (a : ℤ) (ha : a ≠ 0) :
    ∏ᶠ v : FinitePlace K, v (a : K) = (|(a : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  have h := prod_abs_eq_one (K := K) (x := (a : K)) (by exact_mod_cast ha)
  have h2 : ∏ w : InfinitePlace K, w (a : K) ^ w.mult = |(a : ℝ)| ^ Module.finrank ℚ K := by
    simp_rw [inf_int]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [h2] at h
  exact eq_inv_of_mul_eq_one_right h

lemma finprod_le_of_one_le {α : Type} {f g : α → ℝ} (hf : ∀ a, 1 ≤ f a) (hfg : ∀ a, f a ≤ g a)
    (hg : Function.HasFiniteMulSupport g) : ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  have hf' : Function.HasFiniteMulSupport f := by
    refine Set.Finite.subset hg ?_
    intro a ha
    simp only [Function.mem_mulSupport] at ha ⊢
    intro hga
    have h1 := hfg a
    rw [hga] at h1
    exact ha (le_antisymm h1 (hf a))
  exact finprod_le_finprod₀ hf' (fun a => zero_le_one.trans (hf a)) hg (fun a => hfg a)

lemma hasFiniteMulSupport_max_one₂ (z : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max 1 (v z)) := by
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero, zero_le_one, max_eq_left]
    exact Function.hasFiniteMulSupport_one
  · exact Function.hasFiniteMulSupport_one.max (FinitePlace.hasFiniteMulSupport hz)

lemma hasFiniteMulSupport_inv_natCast (n : ℕ) (hn : 1 ≤ n) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => (v (n : K))⁻¹) := by
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (FinitePlace.hasFiniteMulSupport hn0).inv

lemma sup_one_le {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) : 1 ≤ ⨆ o, f (projectivePointOfAffine x o) :=
  Finite.le_ciSup_of_le none (by simp [projectivePointOfAffine, hf])

lemma sup_le_of {F : Type} [Field F] {ι : Type} (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) (B : ℝ) (hB : 1 ≤ B) (h : ∀ i, f (x i) ≤ B) : ⨆ o, f (projectivePointOfAffine x o) ≤ B := by
  refine ciSup_le ?_
  intro o
  cases o with
  | none => simpa [projectivePointOfAffine, hf] using hB
  | some i => exact h i

lemma projectivePointOfAffine_ne_zero {F : Type} [Field F] {ι : Type} (x : ι → F) : projectivePointOfAffine x ≠ 0 := by
  intro h
  have := congrFun h none
  simp [projectivePointOfAffine] at this

end

end IsogenyEstimate.G.PolynomialHeightBounds

namespace IsogenyEstimate.G.PolynomialHeightBounds

open NumberField Polynomial Height Real

noncomputable section

theorem mulHeight_projectivePointOfAffine_le (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K)
    (k m n : ℕ) (c : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hfin : ∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m)
    (hinf : ∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) :
    mulHeight (projectivePointOfAffine y) ≤
      c ^ Module.finrank ℚ K * mulHeight₁ l ^ k * (n : ℝ) ^ (Module.finrank ℚ K * m) := by
  set d := Module.finrank ℚ K with hd
  have hn0 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [NumberField.mulHeight_eq (projectivePointOfAffine_ne_zero y), NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, (⨆ o, v (projectivePointOfAffine y o)) ^ v.mult ≤
      c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
    calc ∏ v : InfinitePlace K, (⨆ o, v (projectivePointOfAffine y o)) ^ v.mult
        ≤ ∏ v : InfinitePlace K, (c * max (v l) 1 ^ k) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (sup_one_le (fun z => v z) (map_one v) y)) _
          · intro v _
            apply pow_le_pow_left₀ ((zero_le_one).trans (sup_one_le (fun z => v z) (map_one v) y))
            apply sup_le_of (fun z => v z) (map_one v) y
            · exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (le_max_right _ _))
            · intro i
              rw [max_comm]
              exact hinf v i
      _ = c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
          rw [← Finset.prod_pow]
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          rw [mul_comm]
  have hfm : Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v l) 1) := by
    simpa only [max_comm] using hasFiniteMulSupport_max_one₂ (K := K) l
  have hg1 : Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v l) 1 ^ k) := hfm.pow k
  have hg2 : Function.HasFiniteMulSupport (fun v : FinitePlace K => ((v (n : K))⁻¹) ^ m) :=
    (hasFiniteMulSupport_inv_natCast n hn).pow m
  have hP2 : ∏ᶠ v : FinitePlace K, ((v (n : K))⁻¹) ^ m = (n : ℝ) ^ (d * m) := by
    rw [← finprod_pow (hasFiniteMulSupport_inv_natCast n hn) m, finprod_inv_distrib]
    have h := finprod_int (K := K) (n : ℤ) (by exact_mod_cast (show n ≠ 0 by omega))
    simp only [Int.cast_natCast, Nat.abs_cast] at h
    rw [h, inv_inv, ← pow_mul]
  have hB : ∏ᶠ v : FinitePlace K, (⨆ o, v (projectivePointOfAffine y o)) ≤
      (∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m) := by
    calc ∏ᶠ v : FinitePlace K, (⨆ o, v (projectivePointOfAffine y o))
        ≤ ∏ᶠ v : FinitePlace K, (max (v l) 1 ^ k * ((v (n : K))⁻¹) ^ m) := by
          apply finprod_le_of_one_le
          · intro v
            exact sup_one_le (fun z => v z) (map_one v) y
          · intro v
            apply sup_le_of (fun z => v z) (map_one v) y
            · have h1 : 1 ≤ (v (n : K))⁻¹ := by
                have hp : 0 < v (n : K) := FinitePlace.pos_iff.mpr hn0
                have h2 := fin_int_le v (n : ℤ)
                rw [Int.cast_natCast] at h2
                exact (one_le_inv₀ hp).mpr h2
              exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) (one_le_pow₀ h1)
            · intro i
              rw [max_comm]
              exact hfin v i
          · exact hg1.mul hg2
      _ = (∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m) := by
          rw [finprod_mul_distrib hg1 hg2, hP2, ← finprod_pow hfm k]
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, (⨆ o, v (projectivePointOfAffine y o)) :=
    finprod_nonneg (fun v => (zero_le_one).trans (sup_one_le (fun z => v z) (map_one v) y))
  have hC0 : 0 ≤ c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
    have : 0 ≤ ∏ v : InfinitePlace K, max (v l) 1 ^ v.mult :=
      Finset.prod_nonneg (fun v _ => pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _)
    have hc0 : 0 ≤ c := by linarith
    positivity
  calc (∏ v : InfinitePlace K, (⨆ o, v (projectivePointOfAffine y o)) ^ v.mult) * ∏ᶠ v : FinitePlace K, (⨆ o, v (projectivePointOfAffine y o))
      ≤ (c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k) *
          ((∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m)) :=
        mul_le_mul hA hB hF0 hC0
    _ = _ := by ring

end

end IsogenyEstimate.G.PolynomialHeightBounds

namespace IsogenyEstimate.G

open NumberField Height

theorem height_bound_of_local_bounds : IsogenyEstimate.G.G7c := by
  intro K _ _ ι _ y l k m n c hn hc hfin hinf
  have h := PolynomialHeightBounds.mulHeight_projectivePointOfAffine_le K ι y l k m n c hn hc hfin hinf
  have hH := mulHeight₁_pos l
  have hc0 : 0 < c := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  have h2 := Real.log_le_log (mulHeight_pos _) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  exact h2.trans (le_of_eq (by ring))

end IsogenyEstimate.G
