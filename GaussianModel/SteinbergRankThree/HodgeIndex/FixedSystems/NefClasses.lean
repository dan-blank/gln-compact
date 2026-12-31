import GaussianModel.SteinbergRankThree.HodgeIndex.Classes

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Fixed

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y : Sys Ω} {h a b α β ξ : V.Cl} {v : ℝ}

theorem cls_one : V.cls 1 = 0 := by simpa using cls_mul (V := V) .one .one

theorem cls_pow (x : V.Finite X) (m : ℕ) : V.cls (X ^ m) = (m : ℝ) • V.cls X := by
  induction m <;> simp [*, cls_one, pow_succ, cls_mul (x.pow _) x, add_smul]

theorem cls_prod {ι : Type*} {s : Finset ι} {X : ι → Sys Ω} (x : ∀ a ∈ s, V.Finite (X a)) : V.cls (∏ a ∈ s, X a) = ∑ a ∈ s, V.cls (X a) := by
  induction s using Finset.cons_induction with
  | empty => exact cls_one
  | cons a s _ ih => rw [Finset.forall_mem_cons] at x; rw [Finset.prod_cons, Finset.sum_cons, cls_mul x.1 (.prod x.2), ih x.2]

theorem vol_up (x : V.Finite X) : V.powers.vol (up X) = V.cls X ⬝ V.cls X := (pure_up_of x (hasVolume x)).2

theorem cls_dot_self (x : V.Finite X) (h : V.HasVolume X v) : V.cls X ⬝ V.cls X = v := vol_up x ▸ (pure_up_of x h).2

theorem hull_up (x : V.Finite X) {Λ : ℝ} (l : 0 ≤ Λ) : V.powers.hull (up X) Λ = min (V.cls X ⬝ V.cls X) Λ := vol_up x ▸ (pure_up x).hull_eq l

theorem inter_up (x : V.Finite X) (y : V.Finite Y) : V.powers.inter (up X) (up Y) = V.cls X ⬝ V.cls Y := by
  have := Family.vol_mul (rational_up x) (rational_up y)
  simp only [← map_mul, vol_up, x, y, x.mul y, cls_mul, dot_add, add_dot, dot_comm (V.cls Y) (V.cls X)] at this
  linarith

theorem cls_le_of_eventually (x : V.Finite X) (c : ∀ ε > 0, ∀ᶠ n in atTop, Sys.Covers V.const ε (X ^ n) (Y ^ n)) : V.cls Y ≤ V.cls X := by
  intro Z
  by_cases y : V.Finite Y
  swap; · simpa [cls_of_not y] using cls_dot_nonneg X Z
  by_cases z : V.Finite Z
  swap; · simp [cls_of_not z]
  rw [dot_comm, dot_comm (V.cls X), ← inter_up z x, ← inter_up z y]
  exact Family.Covers.inter_le (fun ε e => ((tendsto_add_atTop_nat 1).eventually (c ε e)).filter_mono Nat.hyperfilter_le_atTop)
    (rational_up z) (rational_up x) (rational_up y).over

theorem cls_le_of_covers (x : V.Finite X) (c : Sys.Covers V.const 0 X Y) : V.cls Y ≤ V.cls X := by
  by_cases y : V.Finite Y
  · exact cls_le_of_eventually x fun ε e => .of_forall fun n => (c.pow x.over y.over n).mono (by simpa using e.le)
  · exact fun Z => by simpa [cls_of_not y] using cls_dot_nonneg X Z

@[elab_as_elim] theorem Nef.induction {P : V.Cl → Prop} (closed : IsClosed {a | P a}) (of : ∀ X, V.Finite X → ∀ t ≥ (0 : ℝ), P (t • V.cls X))
    (n : Nef ξ) : P ξ := closure_minimal (t := {a | P a}) (by
  rintro _ ⟨X, t, p, rfl⟩
  by_cases x : V.Finite X
  exacts [of X x t p, by simpa [cls_of_not x] using of 1 .one 0 le_rfl]) closed n

theorem isClosed_nef : IsClosed {ξ : V.Cl | Nef ξ} := isClosed_closure

theorem nef_zero : Nef (0 : V.Cl) := cls_one (V := V) ▸ nef_cls 1

theorem Nef.smul {t : ℝ} (x : Nef α) (p : 0 ≤ t) : Nef (t • α) :=
  x.induction (isClosed_nef.preimage (continuous_const_smul t)) fun X _ s q => subset_closure ⟨X, _, mul_nonneg p q, mul_smul ..⟩

theorem Nef.add (x : Nef α) (y : Nef β) : Nef (α + β) := by
  refine x.induction (isClosed_nef.preimage (continuous_add_const β)) fun X x s p => ?_
  refine y.induction (isClosed_nef.preimage (continuous_const_add _)) fun Y y t q => ?_
  refine isClosed_nef.mem_of_tendsto (((tendsto_floor p).smul_const _).add ((tendsto_floor q).smul_const _)) (.of_forall fun n => ?_)
  simpa [cls_mul (x.pow _) (y.pow _), cls_pow, x, y, smul_smul, div_eq_inv_mul] using
    (nef_cls (V := V) (X ^ ⌊s * n⌋₊ * Y ^ ⌊t * n⌋₊)).smul (inv_nonneg.2 n.cast_nonneg)

theorem nef_axis : Nef (axis : V.Cl) := let ⟨X, _, p, e⟩ := axis_eq (V := V); e ▸ (nef_cls X).smul p.le

theorem Nef.dot_le (x : Nef α) (l : a ≤ b) : α ⬝ a ≤ α ⬝ b :=
  x.induction (isClosed_le (by fun_prop) (by fun_prop)) fun X _ t p => by simpa [dot_comm (V.cls X)] using mul_le_mul_of_nonneg_left (l X) p

theorem Nef.nonneg (x : Nef α) : 0 ≤ α := x.induction isClosed_Ici fun X _ t p Y => by simpa using mul_nonneg p (cls_dot_nonneg X Y)

theorem Nef.dot_nonneg (x : Nef α) (y : Nef β) : 0 ≤ α ⬝ β := by simpa using x.dot_le y.nonneg

theorem Nef.timelike (x : Nef α) (p : 0 < α ⬝ α) : Timelike α := timelike_axis.of_pos p (nef_axis.dot_nonneg x)

theorem Nef.sqrt_mul_le (x : Nef α) (y : Nef β) : √(α ⬝ α) * √(β ⬝ β) ≤ α ⬝ β :=
  timelike_axis.sqrt_mul_le (x.dot_nonneg x) (nef_axis.dot_nonneg x) (y.dot_nonneg y) (nef_axis.dot_nonneg y)

theorem cls_const (x : X.Over V.const V.const) : V.cls X = 0 :=
  (cls_one (V := V) ▸ cls_le_of_covers .one (Polarised.one_covers x)).antisymm (nef_cls X).nonneg

theorem nonneg_of_sq (t : Timelike h) (p : 0 ≤ a ⬝ a) (d : 0 ≤ h ⬝ a) : 0 ≤ a := fun X =>
  le_trans (by rw [zero_dot]; positivity) (timelike_axis.sqrt_mul_le p (t.axis_nonneg p d) (cls_dot_nonneg X X) (nef_axis.dot_nonneg (nef_cls X)))

theorem _root_.SteinbergRankThree.Hodge.Timelike.nonneg (t : Timelike h) : 0 ≤ h := nonneg_of_sq t t.pos.le t.pos.le

theorem _root_.SteinbergRankThree.Hodge.Timelike.eventually (t : Timelike h) : ∀ᶠ a in 𝓝 h, Timelike a := by
  filter_upwards [((continuous_id.hodgeDot continuous_id).tendsto h).eventually_const_lt t.pos,
    ((continuous_const.hodgeDot continuous_id).tendsto h).eventually_const_lt t.forward] with a p q using ⟨p, q⟩

theorem exists_le_norm_smul (t : Timelike h) : ∃ C, ∀ a : V.Cl, a ≤ (C * ‖a‖) • h := by
  obtain ⟨r, p, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 t.eventually
  refine ⟨r⁻¹, fun a => ?_⟩
  obtain rfl | z := eq_or_ne a 0
  · simp
  have q : 0 < r⁻¹ * ‖a‖ := by positivity
  rw [← inv_smul_le_iff_of_pos q, ← sub_nonneg]
  exact (k (by simp [norm_smul, abs_of_pos p, mul_right_comm _ r, z])).nonneg

theorem exists_norm_le_dot (t : Timelike h) : ∃ C > 0, ∀ ξ : V.Cl, Nef ξ → ‖ξ‖ ≤ C * (h ⬝ ξ) := by
  obtain ⟨C, p, k⟩ := t.exists_norm_le
  refine ⟨√(2 * C), by positivity, fun ξ n => ?_⟩
  have : 0 ≤ h ⬝ ξ := by simpa [dot_comm ξ] using n.dot_le t.nonneg
  refine abs_norm ξ ▸ abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [k ξ, mul_nonneg p.le (mul_nonneg t.pos.le (n.dot_nonneg n))]

end SteinbergRankThree.Hodge.Variety
