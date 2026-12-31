import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Hodge

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Bound.Layers Finset FormsAsCovers.Language Transport Filter
open Grand.Limit (Divisors IsConvex)

theorem exists_offset {G B S P R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
    [Ring R] [BigLength R] [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {q Ω W U : G} (X : Tests.Cox 𝔸 P) (nef : Ω ∈ A.nef) (am : IsAmple A (q + Ω)) (D0 : 0 ≤ X.ord (W - Ω))
    (le : X.ord (W - Ω) ≤ X.ord U) (dW : Dom A q W) (dom : Dom A q U) (E : 𝔸.Mod R) :
    ∃ I N, IsSplit A (q + Ω) q (hodgeCostConstant r) (X.form U) E I N ∧ size (q + Ω) I ≤ hodgeCostConstant r * size q E := by
  obtain ⟨κ, p, e⟩ : ∃ κ > (0 : ℝ), (factors r + 1) * (reach r + 1) * κ = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have one : (1 : ℝ) ≤ (factors r + 1) * (reach r + 1) := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have l : κ ≤ 1 := by nlinarith
  have n := dom.nef
  have small {W} (dom : Dom A q W) {x y : ℝ} (p : 0 ≤ x) (l : x ≤ y) : Dom A (y • q) (x • W) := (dom.smul p).of_le n l
  have eff {g x} (p : (0 : ℝ) ≤ x) (l : 0 ≤ X.ord g) : 0 ≤ X.ord (x • g) := by simpa using smul_nonneg p l
  have W0 := D0.trans le
  have am' : IsAmple A (q + κ • Ω) := by convert (am.smul p).add (A.nef.smul_mem (sub_nonneg.2 l) n) using 1; module
  have rest : 0 ≤ (reach r + 1) * κ := by positivity
  have few : 0 ≤ factors r * ((reach r + 1) * κ) := by positivity
  have dvd : X.form (κ • (W - Ω)) ^ reach r ∣ X.form (((reach r + 1) * κ) • U) := by
    rw [← X.form_smul (eff p.le D0)]
    refine Dvd.intro _ (X.form_sub (eff (by simp) (eff p.le D0)) (sub_nonneg.1 ?_))
    convert add_nonneg (eff p.le W0) (eff (x := reach r * κ) (g := U - (W - Ω)) (by positivity) (by rwa [map_sub, sub_nonneg])) using 1
    simp only [map_smul, map_sub]; module
  obtain ⟨I, N, s, sz⟩ := exists_split (y := X.form (((reach r + 1) * κ) • U)) am' (by
    rw [X.form_g]; exact ((small dom (y := 1) few (by linarith)).add (.zero (A.nef.smul_mem p.le nef))).congr) E
  have d₁ : Dom A (((factors r + 1) * (reach r + 1) : ℝ) • (q + κ • Ω)) (q + Ω) := .of_nef am.nef <| by
    convert A.nef.smul_mem (sub_nonneg.2 one) n using 1; linear_combination (norm := module) e • Ω
  have d₂ : Dom A (((factors r + 1) * (reach r + 1) : ℝ) • (q + Ω)) (q + κ • Ω) :=
    .of_le (x := 1) am.nef (.of_nef am'.nef (by convert A.nef.smul_mem (sub_nonneg.2 l) nef using 1; module)) one
  have change {c} {Y : 𝔸.Mod R} (u : Under A (q + κ • Ω) c Y E) := u.change am'.nef am.nef one d₁ d₂
  have like {Y : 𝔸.Mod R} : Like A (q + κ • Ω) (q + κ • Ω) Y E → Like A (q + Ω) q Y E := fun ⟨⟨_, u⟩, k, v⟩ =>
    ⟨⟨_, change u⟩, fun _ d => k (d.mono (by simpa using A.nef.smul_mem p.le nef)), v⟩
  rw [hodgeCostConstant_def]
  refine ⟨I, N, ⟨like s.1, like s.2, (change s.3).mono (le_max_left ..), (change s.4).mono (le_max_left ..), s.kills.of_dvd ?_,
    fun t a => s.test fun _ _ _ e x y z => a e (like x) (like y) (like z)⟩, ?_⟩
  · rw [← X.form_smul (eff rest W0)]
    refine Dvd.intro _ (X.form_sub (eff (by simp) (eff rest W0)) ?_)
    rw [smul_smul, map_smul]; exact smul_le_of_le_one_left W0 (by linarith)
  have := cost_twist_constant_pos r ((factors r + 1) * (reach r + 1)); have := (scale r).one_le_C; have := size_nonneg q E
  grw [size_le am'.nef d₁, sz, ← le_max_right, sum_le_card_nsmul _ _ _ fun k a => sum_le_card_nsmul _ _ (cost r (2 * reach r + 1) * size q E) fun j b =>
    (rankRow_le ((pow_dvd_pow _ (mem_range_succ_iff.1 b)).trans dvd) E _).trans (row_le n ?_ E)]
  · simp [mul_assoc]
  replace a : (k : ℝ) ≤ factors r := mod_cast (mem_range.1 a).le
  replace b : (j : ℝ) ≤ reach r := mod_cast mem_range_succ_iff.1 b
  rw [pow_g, X.form_g, X.form_g]
  exact (((Dom.of_abs (x := j) (y := reach r) n (by simpa using b)).add (small dW (x := j * κ) (by positivity) le_rfl)).add
    (small dom (x := k * ((reach r + 1) * κ)) (y := reach r + 1 - j * κ) (by positivity) (by nlinarith))).congr

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {a Δ K : ℝ} {Y : ι → X.Over} {H : ι → (convex P).Convex} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)]
  [∀ i, Algebra ℚ (R i)] {l : Filter ι} {q Ω W U U' Z : ∀ i, Deg (H i)} {𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop} {t : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → ℝ}

variable (d) in
theorem zero_le_hodgeCostConstant : 0 ≤ hodgeCostConstant d := by
  have := cost_twist_constant_pos d ((factors d + 1) * (reach d + 1)); have := (scale d).one_le_C; have := cost_twist_constant_pos d 1; have := localCostSliceConstant_pos (r := d)
  rw [hodgeCostConstant_def, changeCostConstant, imageCostMassFactor, sliceCostConst]; exact le_max_of_le_left (by positivity)

end FormsAsCovers.Summit.Robustness.Hodge
