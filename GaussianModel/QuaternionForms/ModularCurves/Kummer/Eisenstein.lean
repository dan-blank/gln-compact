import GaussianModel.QuaternionForms.ModularCurves.Kummer.Characters

noncomputable section
namespace QuaternionForms.Modular
open UpperHalfPlane EisensteinSeries CongruenceSubgroup Filter Topology Matrix
open scoped MatrixGroups Manifold

namespace Eisenstein

def series (φ : (Fin 2 → ℤ) → ℂ) (τ : ℍ) : ℂ := ∑' v, φ v * eisSummand 12 v τ

variable {φ : (Fin 2 → ℤ) → ℂ}

theorem series_smul (φ) (γ : SL(2, ℤ)) (τ : ℍ) : series φ (γ • τ) = denom γ τ ^ 12 * series (fun v => φ (v ᵥ* γ⁻¹.1)) τ := by
  have e (γ : SL(2, ℤ)) (v) : v ᵥ* γ.1 ᵥ* γ⁻¹.1 = v := by rw [vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]; simp
  rw [series, series, ← tsum_mul_left, eq_comm, ← Equiv.tsum_eq ⟨(· ᵥ* γ.1), (· ᵥ* γ⁻¹.1), e γ, fun v => by simpa only [inv_inv] using e γ⁻¹ v⟩]
  exact tsum_congr fun v => by simp only [Equiv.coe_fn_mk, e, eisSummand_SL2_apply, zpow_ofNat]; ring

variable (h : ∀ v, ‖φ v‖ ≤ 1)

theorem exists_bound (A : ℝ) {B : ℝ} (hB : 0 < B) : ∃ u : (Fin 2 → ℤ) → ℝ, Summable u ∧
    ∀ τ ∈ verticalStrip A B, ∀ v (c : ℂ), ‖c‖ ≤ 1 → ‖c * eisSummand 12 v τ‖ ≤ u v :=
  ⟨_, (summable_one_div_norm_rpow (k := 12) (by norm_num)).mul_left (r ⟨⟨A, B⟩, hB⟩ ^ (-12 : ℝ)), fun τ m v c l => by
    grw [norm_mul, l, ← summand_bound_of_mem_verticalStrip (k := 12) (by norm_num) v hB m]; simp [eisSummand]⟩

include h

theorem bounded : IsBoundedAtImInfty (series φ) := by
  obtain ⟨u, s, b⟩ := exists_bound (1 : ℕ) one_pos
  refine isBoundedAtImInfty_iff.2 ⟨∑' v, u v, 1, fun τ l => ?_⟩
  obtain ⟨n, m⟩ := ModularGroup_T_zpow_mem_verticalStrip τ one_pos
  generalize (1 : ℕ) * n = n at m
  rw [← inv_smul_smul (ModularGroup.T ^ n) τ, series_smul, ← _root_.zpow_neg, ModularGroup.denom_apply, ModularGroup.coe_T_zpow, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by simp)).trans (tsum_of_norm_bounded s.hasSum fun v => b _ (verticalStrip_anti_right _ l m) v _ (h _))

theorem ne_zero (k : ∀ v, v 0 = 0 → φ v = 0 ∨ φ v = 1) (e : φ ![0, 1] = 1) : series φ ≠ 0 := fun z => by
  obtain ⟨u, s, b⟩ := exists_bound 0 one_pos
  let τ (n : ℕ) : ℍ := ⟨⟨0, n + 1⟩, n.cast_add_one_pos⟩
  let g (v : Fin 2 → ℤ) : ℝ := if v 0 = 0 then ‖φ v‖ * (v 1 ^ 12 : ℝ)⁻¹ else 0
  have t (v) : Tendsto (fun n => φ v * eisSummand 12 v (τ n)) atTop (𝓝 (g v)) := by
    by_cases c : v 0 = 0
    · obtain e | e := k v c <;> simp [g, c, e, eisSummand]
    have : Tendsto (fun n => ‖v 0 * (τ n : ℂ) + v 1‖) atTop atTop := tendsto_atTop_mono (fun n => le_trans (by
      have : (1 : ℝ) ≤ |(v 0 : ℝ)| := mod_cast Int.one_le_abs c
      simp [τ]; grw [← this, ← le_abs_self]; simp) (Complex.abs_im_le_norm _)) tendsto_natCast_atTop_atTop
    simpa [g, c, eisSummand] using ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 this)).pow 12).const_mul (φ v)
  replace b (n v) := b (τ n) (by simp [verticalStrip, τ]) v _ (h v)
  have z (n) : ∑' v, φ v * eisSummand 12 v (τ n) = 0 := congrFun z (τ n)
  have := tendsto_nhds_unique ((tendsto_tsum_of_dominated_convergence s t (.of_forall b)).congr z) tendsto_const_nhds
  refine ((s.of_norm_bounded (f := g) fun v => by simpa using le_of_tendsto' (t v).norm (b · v)).tsum_pos (fun v => ?_) ![0, 1] (by simp [g, e])).ne' (mod_cast this)
  simp only [g]; split <;> positivity

end Eisenstein
open Eisenstein

end QuaternionForms.Modular
