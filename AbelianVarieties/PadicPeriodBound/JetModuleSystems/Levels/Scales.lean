import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ReadingTruncation

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open PeriodBoundJetGap (Fld)

def IsSmallAgainst (U : Filter ℕ) (f g : ℕ → ℕ) : Prop := ∀ a : ℕ, ∀ᶠ j in U, a * (f j + 1) ≤ g j
namespace IsSmallAgainst
variable {U : Filter ℕ} {f f' g g' : ℕ → ℕ}
theorem le (h : IsSmallAgainst U f g) (a) : ∀ᶠ j in U, a * f j ≤ g j := (h a).mono fun _ h => (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h
theorem lt (h : IsSmallAgainst U f g) : ∀ᶠ j in U, f j < g j := (h 1).mono fun _ h => by omega
theorem mono (h : IsSmallAgainst U f g) (l : ∀ᶠ j in U, f' j ≤ f j) (r : ∀ᶠ j in U, g j ≤ g' j) : IsSmallAgainst U f' g' := fun a => by
  filter_upwards [h a, l, r] with j h l r using ((Nat.mul_le_mul_left _ (Nat.succ_le_succ l)).trans h).trans r
theorem trans (h : IsSmallAgainst U f g) (h' : IsSmallAgainst U g g') : IsSmallAgainst U f g' := h.mono (.of_forall fun _ => le_rfl) (h'.lt.mono fun _ => le_of_lt)
theorem top (h : IsSmallAgainst U f g) : Tendsto g U atTop := tendsto_atTop.2 fun a => (h a).mono fun _ h => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h
theorem of_le (t : Tendsto g U atTop) (h : ∀ a, ∀ᶠ j in U, a * f j ≤ g j) : IsSmallAgainst U f g := fun a => by
  filter_upwards [h (2 * a), t.eventually_ge_atTop (2 * a)] with j h h'
  rw [mul_assoc] at h; rw [mul_add]; omega
theorem mul (h : IsSmallAgainst U f g) (l : ∀ᶠ j in U, f' j ≤ g' j ∧ 0 < g' j) : IsSmallAgainst U (fun j => f' j * f j) fun j => g' j * g j := fun a => by
  filter_upwards [h a, l] with j h l
  have := Nat.mul_le_mul_left (g' j) h
  have := Nat.mul_le_mul_left a (Nat.add_le_add (Nat.mul_le_mul_right (f j) l.1) l.2)
  nlinarith
theorem const (h : IsSmallAgainst U f g) (i : ℕ) : IsSmallAgainst U (fun j => i * f j) g := of_le h.top fun a => (h.le (a * i)).mono fun _ h => by rwa [← mul_assoc]
theorem add (h : IsSmallAgainst U f g) (h' : IsSmallAgainst U f' g) : IsSmallAgainst U (fun j => f j + f' j) g := of_le h.top fun a => by
  filter_upwards [h.le (2 * a), h'.le (2 * a)] with j h h'
  rw [mul_assoc] at h h'; rw [mul_add]; omega
theorem div (h : IsSmallAgainst U (fun j => (f j + 1) * g' j) g) (p : ∀ᶠ j in U, 0 < g' j) : IsSmallAgainst U f fun j => g j / g' j := fun a => by
  filter_upwards [h.le a, p] with j h p using (Nat.le_div_iff_mul_le p).2 (by rwa [mul_assoc])
theorem lim (h : IsSmallAgainst U f g) : Tendsto (fun j => (f j : ℝ) / g j) U (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a l => .of_forall fun j => l.trans_le (by positivity), fun a l => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt a⁻¹
  filter_upwards [h n, h.lt] with j h p
  rw [div_lt_iff₀ (Nat.cast_pos.2 (by omega))]
  have : (n : ℝ) * (f j + 1) ≤ g j := by exact_mod_cast h
  have e := mul_inv_cancel₀ l.ne'
  have : (0 : ℝ) ≤ f j := Nat.cast_nonneg _
  nlinarith [mul_lt_mul_of_pos_left hn l]
theorem real (h : IsSmallAgainst U f g) (C : ℝ) : ∀ᶠ j in U, C * f j ≤ g j := (h.le ⌈C⌉₊).mono fun j h =>
  (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _)).trans (by exact_mod_cast h)
theorem pow (t : Tendsto g U atTop) {i i' : ℕ} (h : i < i') : IsSmallAgainst U (g · ^ i) (g · ^ i') := fun a => by
  filter_upwards [t.eventually_ge_atTop (2 * a + 1)] with j p
  have := Nat.one_le_pow i _ (show 0 < g j by omega)
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) h)
  rw [pow_succ]; nlinarith
end IsSmallAgainst

variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
theorem tendsto_logScale_atTop₂ : Tendsto c.lg c.UU atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp c.Q_top)
theorem tau_le_log_and_log_lt_tau_add_one : ∀ᶠ j in c.UU, (c.τ j : ℝ) ≤ c.lg j ∧ c.lg j < c.τ j + 1 :=
  c.num.mono fun j h => by rw [h.1]; exact ⟨Nat.floor_le (Real.log_natCast_nonneg _), Nat.lt_floor_add_one _⟩
theorem τ_top : Tendsto c.τ c.UU atTop := (tendsto_nat_floor_atTop.comp c.tendsto_logScale_atTop₂).congr' (c.num.mono fun _ h => h.1.symm)
theorem two_pow : ∀ᶠ j in c.UU, 2 ^ c.τ j ≤ c.Q j ∧ c.Q j ≤ 3 ^ (c.τ j + 1) := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.Q_top.eventually_gt_atTop 0] with j h p
  have e : (c.Q j : ℝ) = Real.exp (c.lg j) := (Real.exp_log (Nat.cast_pos.2 p)).symm
  constructor <;> rw [← Nat.cast_le (α := ℝ), e] <;> push_cast
  · exact (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le (Real.exp_le_exp.2 h.1))
  · refine (Real.exp_le_exp.2 h.2.le).trans (le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _))
    rw [Real.exp_one_pow]; simp
theorem τ_Q (i : ℕ) : IsSmallAgainst c.UU (c.τ · ^ i) c.Q := .of_le c.Q_top fun a => by
  have := ((tendsto_pow_const_div_const_pow_of_one_lt i (one_lt_two (α := ℝ))).const_mul (a : ℝ)).eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp))
  filter_upwards [c.τ_top.eventually this, c.two_pow] with j h p
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  exact le_trans (by exact_mod_cast h.le) p.1
variable {c} {z v u z' v' u' p : ℕ → ℕ}
variable {w : Win c.F}
theorem mem_pr4 {X : ℕ} {p : Nat.Primes} : p ∈ pr4 X ↔ (X ≤ p.1 ∧ p.1 ≤ 2 * X) ∧ p.1 % 4 = 1 := by
  rw [pr4]; exact Finset.mem_subtype.trans (by simp)
end Cx

end JetModuleSystems.S
