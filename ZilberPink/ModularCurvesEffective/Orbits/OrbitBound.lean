import Mathlib
import ZilberPink.ModularCurves.GeneralField.LargeOrbitsTransfer
import ZilberPink.ModularCurves.GaloisOrbits.LargeOrbitsConditional
import ZilberPink.ModularCurves.GaloisOrbits.LevelBound
import ZilberPink.ModularCurves.GaloisOrbits.HeightBound
import ZilberPink.ModularCurvesEffective.Statement
import ZilberPink.ModularCurvesEffective.TowerArithmetic
import ZilberPink.ModularCurvesEffective.Defs
import ZilberPink.ModularCurvesEffective.CountingOrbitStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.LargeGaloisOrbitBound

noncomputable section

theorem two_pow_le {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem one_le_V {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem mul_pow_add_one_le_pow_of_le_two_pow {V A c : ℝ} (hV : 2 ≤ V) (hAV : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := one_le_V hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (two_pow_le hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with hPd
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have h11 : (2048 : ℝ) ≤ V ^ 11 := by
    have := two_pow_le hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [hPd, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul hAV hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have s3 : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have s4 : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right h11 (by positivity)
  nlinarith

theorem kk_six_le_pow {V A : ℝ} (hV : 2 ≤ V) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk
  exact mul_pow_add_one_le_pow_of_le_two_pow hV hAV (by norm_num) 6 B (by norm_num)

theorem kk_seventyTwo_le_pow {V A : ℝ} (hV : 2 ≤ V) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk
  exact mul_pow_add_one_le_pow_of_le_two_pow hV hAV (by norm_num) 9 B (by norm_num)

theorem one_le_orbitConstant {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B m := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem c1_le {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.c1 A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))) := by
  have hV1 := one_le_V hV
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.c1
  have hk := kk_six_le_pow hV hAV B
  have hk0 : 0 ≤ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 := by linarith [one_le_orbitConstant hA1 B 6]
  have h6 : (6 : ℝ) ≤ V ^ 3 := by
    have := two_pow_le hV 3
    norm_num at this
    linarith
  have hc : IsogenyEstimate.isogenyEstimateConstant ^ 2 ≤ V ^ 14400 := by
    unfold IsogenyEstimate.isogenyEstimateConstant
    have h10 : (10 : ℝ) ≤ V ^ 4 := by
      have := two_pow_le hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) h10 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have h360 : (360 : ℝ) ≤ V ^ 9 := by
    have := two_pow_le hV 9
    norm_num at this
    linarith
  have hkp : ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2)) := by
    calc ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (IsogenyEstimate.k1 + 2) :=
          pow_le_pow_left₀ hk0 hk _
      _ = _ := by rw [← pow_mul]
  have hin : 360 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))]
    exact mul_le_mul h360 hkp (pow_nonneg hk0 _) (pow_nonneg (by linarith) _)
  have hin' : (360 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))) := by
    calc (360 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 6 ^ (IsogenyEstimate.k1 + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hk0 _)) hin _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2))), pow_add V 3 14400]
  have hcIE0 : 0 ≤ IsogenyEstimate.isogenyEstimateConstant ^ 2 := sq_nonneg _
  have t1 : 6 * IsogenyEstimate.isogenyEstimateConstant ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul h6 hc hcIE0 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 hin' (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hk0 _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem c2_le {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (hAV : A ≤ V) (B : ℕ) :
    ZilberPinkModularCurves.G.StabiliserLargeOrbit.c2 A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1)) := by
  have hV1 := one_le_V hV
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.c2
  have hk := kk_seventyTwo_le_pow hV hAV B
  have hk1 := one_le_orbitConstant hA1 B 72
  have hkp : ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 ≤ V ^ ((12 + 9 * (B + 4)) * IsogenyEstimate.k1) := by
    calc ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 ≤ (V ^ (12 + 9 * (B + 4))) ^ IsogenyEstimate.k1 :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have hkp1 : 1 ≤ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 := one_le_pow₀ hk1
  have h10 : (1024 : ℝ) ≤ V ^ 10 := by
    have := two_pow_le hV 10
    norm_num at this
    linarith
  have hin : 576 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * IsogenyEstimate.k1)]
    have : 576 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 + 15 ≤
        1024 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 := by linarith
    refine this.trans ?_
    exact mul_le_mul h10 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kk A B 72 ^ IsogenyEstimate.k1 + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hin _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem exp1_le (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (IsogenyEstimate.k1 + 2)) +
      2 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ ModularCurvesEffective.kap B := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap ModularCurvesEffective.kap IsogenyEstimate.k1
  norm_num
  nlinarith

theorem exp2_le (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * IsogenyEstimate.k1) + ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ ModularCurvesEffective.kap B := by
  unfold ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap ModularCurvesEffective.kap IsogenyEstimate.k1
  norm_num
  nlinarith

theorem x1_final {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    ZilberPinkModularCurves.G.X1 A B d ≤ (2 * A * m) ^ ModularCurvesEffective.kap B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with hVd
  have hV : 2 ≤ V := by nlinarith
  have hV1 := one_le_V hV
  have hAV : A ≤ V := by nlinarith
  have hmV : (m : ℝ) ≤ V := by nlinarith
  have h1 := ZilberPinkModularCurves.G.StabiliserLargeOrbit.x1_le A (by linarith) B d hd
  have h2 := c1_le hV hA1 hAV B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ V ^ (2 * ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B) := by
    calc (d : ℝ) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B ≤ (V ^ 2) ^ ZilberPinkModularCurves.G.StabiliserLargeOrbit.kap B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (exp1_le B)

end

end ModularCurvesEffective.LargeGaloisOrbitBound

namespace ModularCurvesEffective.LargeGaloisOrbitBound

noncomputable section

theorem isCMValueDiscriminantLe_mono {X Y : ℝ} {x : ℂ} (h : ModularCurvesEffective.IsCMValueDiscriminantLe X x) (hXY : X ≤ Y) : ModularCurvesEffective.IsCMValueDiscriminantLe Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

end

end ModularCurvesEffective.LargeGaloisOrbitBound
