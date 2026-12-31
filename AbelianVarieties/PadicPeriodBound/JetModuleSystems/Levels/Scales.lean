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

section
variable {b : Base} {V : Type} [Fintype V] {a a' a'' : MonomialBoxLevel b V}
theorem Times.trans {p p'} (h : Times p a a') (h' : Times p' a' a'') : Times (p' * p) a a'' := by
  filter_upwards [h, h'] with j h h' v using by rw [h', h, Pi.mul_apply, mul_assoc]
theorem Fit.le (h : Fit a a') : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.s j v ≤ a'.s j v := eventually_all.2 fun v =>
  ((h v).eventually (lt_mem_nhds one_pos)).mono fun j h => by
    by_contra l; rw [Nat.div_eq_of_lt (not_le.1 l)] at h; simp at h
end

variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
theorem tendsto_logScale_atTop₂ : Tendsto c.lg c.UU atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp c.Q_top)
theorem tau_le_log_and_log_lt_tau_add_one : ∀ᶠ j in c.UU, (c.τ j : ℝ) ≤ c.lg j ∧ c.lg j < c.τ j + 1 :=
  c.num.mono fun j h => by rw [h.1]; exact ⟨Nat.floor_le (Real.log_natCast_nonneg _), Nat.lt_floor_add_one _⟩
theorem τ_top : Tendsto c.τ c.UU atTop := (tendsto_nat_floor_atTop.comp c.tendsto_logScale_atTop₂).congr' (c.num.mono fun _ h => h.1.symm)
theorem τ_pos : ∀ᶠ j in c.UU, 0 < c.τ j := c.τ_top.eventually_gt_atTop 0
theorem C_pos : 0 < c.C := Nat.pos_of_ne_zero fun e => by
  obtain ⟨j, h, p⟩ := (c.num.and (c.Q_top.eventually_gt_atTop 0)).exists
  have := (h.2.2.2.2.2.2 _ (.inl rfl)).1
  rw [e] at this; simp at this; omega
theorem C_lt : 243 * c.C ≤ c.E := le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 3) (by omega) (show 5 ≤ _ by omega))) c.CE.1
theorem E_pos : 0 < c.E := by have := c.C_pos; have := c.C_lt; omega
theorem κ_le : ∀ᶠ j in c.UU, c.κ j ^ c.B ≤ c.Q j := c.num.mono fun _ h => h.2.2.1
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
theorem τ_κ (i : ℕ) : IsSmallAgainst c.UU (c.τ · ^ i) c.κ := fun a => by
  filter_upwards [(c.τ_Q (i * c.B)).le ((2 * a) ^ c.B), c.num, c.τ_pos] with j h p q
  rw [pow_mul, ← mul_pow] at h
  have := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) (h.trans_lt p.2.2.2.1)
  have := Nat.mul_le_mul_left a (Nat.one_le_pow i _ q)
  nlinarith
theorem κ_top : Tendsto c.κ c.UU atTop := (c.τ_κ 0).top
theorem κ_pos : ∀ᶠ j in c.UU, 0 < c.κ j := c.κ_top.eventually_gt_atTop 0
theorem κτ_κ (i : ℕ) {r r' : ℕ} (h : r < r') : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ i) (c.κ · ^ r') :=
  ((c.τ_κ i).mul (c.κ_pos.mono fun _ p => ⟨le_rfl, pow_pos p r⟩)).mono (.of_forall fun _ => le_rfl) (c.κ_pos.mono fun _ p => Nat.pow_le_pow_right p h)
theorem κτ_Q (i : ℕ) {r : ℕ} (h : r < c.B) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ i) c.Q := (c.κτ_κ i h).mono (.of_forall fun _ => le_rfl) c.κ_le
theorem littleO_mul_tau_cube {f : ℕ → ℕ} (h : IsSmallAgainst c.UU (fun j => f j * c.τ j ^ 3) c.Q) : IsSmallAgainst c.UU f c.D :=
  .div (by simpa only [add_mul, one_mul] using h.add (c.τ_Q 3)) (c.τ_pos.mono fun _ p => pow_pos p _)
theorem littleO_scale {f : ℕ → ℕ} {i : ℕ} (l : i < 8) (h : IsSmallAgainst c.UU (fun j => f j * c.κ j ^ (i * c.E)) c.Q) : IsSmallAgainst c.UU f (c.sc i) :=
  .div (by simpa only [add_mul, one_mul, pow_zero, mul_one] using h.add (c.κτ_Q 0 ((Nat.mul_lt_mul_of_pos_right l c.E_pos).trans_le c.CE.2)))
    (c.κ_pos.mono fun _ p => pow_pos p _)
theorem κτ_sc (t : ℕ) {r i : ℕ} (l : i < 8) (h : r + i * c.E < c.B) : IsSmallAgainst c.UU (fun j => c.κ j ^ r * c.τ j ^ t) (c.sc i) :=
  c.littleO_scale l (by simpa only [pow_add, mul_right_comm] using c.κτ_Q t h)
theorem τ_sc (t : ℕ) {i : ℕ} (l : i < 8) : IsSmallAgainst c.UU (c.τ · ^ t) (c.sc i) := by
  simpa using c.κτ_sc t (r := 0) l (by simpa using (Nat.mul_lt_mul_of_pos_right l c.E_pos).trans_le c.CE.2)
theorem sc_top {i : ℕ} (l : i < 8) : Tendsto (c.sc i) c.UU atTop := (c.τ_sc 0 l).top
theorem sc_Q (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.Q :=
  ((c.κτ_κ t h).mul (((c.sc_top l).eventually_gt_atTop 0).mono fun _ p => ⟨le_rfl, p⟩)).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => Nat.div_mul_le_self _ _)
theorem sc_D (t : ℕ) {r i : ℕ} (l : i < 8) (h : r < i * c.E) : IsSmallAgainst c.UU (fun j => c.sc i j * (c.κ j ^ r * c.τ j ^ t)) c.D :=
  c.littleO_mul_tau_cube (by simpa only [pow_add, mul_assoc] using c.sc_Q (t + 3) l h)
theorem μ_bd (s : Fin 4) : ∀ᶠ j in c.UU, c.Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) ≤ c.μ s j ∧ c.μ s j < l * c.Q j ^ (8 * k + 4 + ![0, k, 2 * k, 8 * k + 4] s) :=
  c.num.mono fun _ h => h.2.2.2.2.2.1 s
theorem N_bd : ∀ᶠ j in c.UU, c.Q j ^ (16 * k + 8) ≤ l ^ c.ν j ∧ l ^ c.ν j < l * c.Q j ^ (16 * k + 8) := (c.μ_bd 3).mono fun j h => by
  rw [(c.μ_dvd 0 j).2] at h; exact (show 8 * k + 4 + (8 * k + 4) = 16 * k + 8 by ring) ▸ h
variable {c} {z v u z' v' u' p : ℕ → ℕ}
variable {w : Win c.F}
theorem mem_pr4 {X : ℕ} {p : Nat.Primes} : p ∈ pr4 X ↔ (X ≤ p.1 ∧ p.1 ≤ 2 * X) ∧ p.1 % 4 = 1 := by
  rw [pr4]; exact Finset.mem_subtype.trans (by simp)
theorem IsContextWindow.bd (h : c.IsContextWindow w) : ∀ᶠ j in c.UU, (c.Q j ≤ (w j).p.1 ∧ (w j).p.1 ≤ 2 * c.Q j) ∧ (w j).p.1 % 4 = 1 := h.mono fun _ => mem_pr4.1
theorem IsContextWindow.top (h : c.IsContextWindow w) : Tendsto (fun j => (w j).p.1) c.UU atTop := tendsto_atTop_mono' _ (h.bd.mono fun _ h => h.1.1) c.Q_top
theorem IsContextWindow.wt (h : c.IsContextWindow w) : ∀ᶠ j in c.UU, c.wt (pw w 1) j = pw w (2 * k - 1) j * c.sc 2 j ∧ c.wt (fun j => (w j).p.1) j = pw w (2 * k - 1) j * c.sc 2 j :=
  h.bd.mono fun j h => by simp only [Cx.wt, pw, pow_one, min_eq_left h.1.2, sc, and_self]
theorem IsContextWindow.weight_littleO (h : c.IsContextWindow w) (t : ℕ) : IsSmallAgainst c.UU (fun j => c.wt (pw w 1) j * c.τ j ^ t) fun j => pw w (2 * k - 1) j * c.D j :=
  ((c.sc_D t (r := 0) (show 2 < 8 by omega) (by simpa using c.E_pos)).mul (.of_forall fun j => ⟨le_rfl, pow_pos (w j).p.2.pos _⟩)).mono
    (h.wt.mono fun _ e => by rw [e.1]; simp [mul_assoc]) (.of_forall fun _ => le_rfl)
end Cx

end JetModuleSystems.S
