import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.Scales
import AbelianVarieties.PadicPeriodBound.ConeSystems.ChoiceOfPlaces
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.ResiduesModPrimePowers

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open PeriodBoundJetGap (Fld)

section
variable {b : Base} {F : Fld} {H H' : ℕ → ℝ}
instance instCountableInterFilterWinMost_abelianVarieties : CountableInterFilter (Most b F H) := by unfold Most; infer_instance
instance {𝒬} : CountableInterFilter (U.mo b F H 𝒬) := by unfold U.mo; infer_instance
theorem most_anti (C : ℝ) (h : ∀ᶠ j in (b.U : Filter ℕ), 0 ≤ H j ∧ H j ≤ C * H' j) : Most b F H' ≤ Most b F H :=
  le_countableGenerate_iff_of_countableInterFilter.2 fun _ ⟨f, ⟨p, C', k⟩, e⟩ => .basic ⟨f, ⟨p, |C'| * C, by
    filter_upwards [h, k] with j h k Q
    exact (k Q).trans ((mul_le_mul (le_abs_self _) h.2 h.1 (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩, e⟩
theorem Bud.nn (h : Bud b H) (j) : 1 ≤ H j := (one_le_pow₀ (b.ge j)).trans (h j)
end
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
instance (X) : CountableInterFilter (c.mo X) := by unfold mo; infer_instance
theorem rank (j) : Module.finrank ℚ (c.F.L j) = 2 := MumfordTateTateForms.VJ.rank_two (c.gi j)
abbrev hb (H : ℕ → ℕ) (j : ℕ) : ℝ := max (c.b.H₀ j ^ 2) (H j)
variable {c} {H H' X : ℕ → ℕ}
theorem eventually_log_logScale_bounds (c : Cx A T x) : ∀ᶠ j in c.UU, 0 < Real.log (c.lg j) ∧ Real.log (c.lg j) ≤ c.τ j := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.tendsto_logScale_atTop₂.eventually_gt_atTop 1] with j h p using ⟨Real.log_pos p, by linarith [Real.log_le_sub_one_of_pos (one_pos.trans p), h.2]⟩
theorem card_k {j} (v : Plc (c.F.L j)) (h : v.p.1 % 4 = 1) : Nat.card v.k = v.p.1 := MumfordTateTateForms.VJ.res_card (c.gi j) v.p.2 h v.max v.mem
theorem pick (Z : ℕ → Set Nat.Primes) (C : ℝ) (q : ∀ᶠ j in c.UU, c.Q j ≤ X j)
    (h : ∀ᶠ j in c.UU, Z j ⊆ pr4 (X j) ∧ X j ≤ C * Real.log (X j) * (Z j).ncard) : ∃ᶠ v in c.mo X, ∀ᶠ j in c.UU, (v j).p ∈ Z j := by
  refine frequently_inf_principal.2 (((cone_selection c.b c.F (fun j => max 1 (4 * X j / Real.log (c.lg j))) (fun j => {v | v.p ∈ Z j}) (fun _ => le_max_left _ _) fun C' => ?_).filter_mono
    (most_anti 1 (c.eventually_log_logScale_bounds.mono fun j p => ⟨by have := p.1; positivity, by simp⟩))).mono fun v a => ⟨by filter_upwards [a, h] with j a h using h.1 a, a⟩)
  filter_upwards [h, q, c.eventually_log_logScale_bounds, (c.τ_Q 1).lt, (Real.tendsto_log_atTop.comp c.tendsto_logScale_atTop₂).eventually_ge_atTop (8 * |C| * |C'|)] with j h q p t g
  choose I h₁ h₂ h₃ using fun p : Z j => MumfordTateTateForms.VJ.ex_place (c.gi j) p.1.2 (mem_pr4.1 (h.1 p.2)).2
  have := (Finset.finite_toSet _).subset h.1 |>.fintype
  let f : Z j → Plc (c.F.L j) := fun p => ⟨p.1, I p, h₁ p, h₂ p, h₃ p⟩
  refine ⟨Finset.univ.image f, fun v m => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 m; exact p.2
  have x1 : (c.τ j : ℝ) < X j := by exact_mod_cast (pow_one (c.τ j) ▸ t).trans_le q
  have x0 : (0 : ℝ) < X j := (p.1.trans_le p.2).trans x1
  have w : Real.log (X j) * (Z j).ncard ≤ 2 * ∑ v ∈ Finset.univ.image f, v.wt := by
    rw [Finset.sum_image fun _ _ _ _ e => Subtype.ext (congrArg Plc.p e), Set.ncard_eq_toFinset_card', Set.toFinset_card, mul_comm, ← nsmul_eq_mul, Finset.mul_sum]
    refine Finset.card_nsmul_le_sum _ _ _ fun p _ => ?_
    rw [Plc.wt, card_k _ (mem_pr4.1 (h.1 p.2)).2, c.rank, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
    exact Real.log_le_log x0 (Nat.cast_le.2 (mem_pr4.1 (h.1 p.2)).1.1)
  have s0 := Finset.sum_nonneg (s := Finset.univ.image f) fun v _ => v.wt_nonneg
  have w' := h.2.trans ((mul_assoc _ _ _).trans_le (mul_le_mul (le_abs_self C) w (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)))
  rw [max_eq_right ((one_le_div p.1).2 (by linarith [p.2])), ← mul_div_assoc, div_le_iff₀ p.1]
  rw [Function.comp] at g
  linarith [mul_le_mul_of_nonneg_left g s0, mul_le_mul (le_abs_self C') w' x0.le (abs_nonneg _)]
theorem mostPlaces_neBot (h : X = c.Q ∨ X = fun j => c.Q j ^ (4 * k + 2)) : (c.mo X).NeBot := (frequently_true_iff_neBot _).1 ((pick (fun j => pr4 (X j)) c.C
  (.of_forall fun _ => by rcases h with rfl | rfl; exacts [le_rfl, Nat.le_self_pow (by omega) _])
  (c.num.mono fun j p => ⟨le_rfl, Set.ncard_coe_finset _ ▸ (p.2.2.2.2.2.2 _ (h.imp (congrFun · j) (congrFun · j))).1⟩)).mono fun _ _ => trivial)
instance : c.most.NeBot := mostPlaces_neBot (.inl rfl)
instance : c.mostP.NeBot := mostPlaces_neBot (.inr rfl)
end Cx

end JetModuleSystems.S
