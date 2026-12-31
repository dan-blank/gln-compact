import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Height
import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Span

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology Real
variable {n a : ℕ} {c : Chain n} {R b : ℝ}

theorem spread_nonneg {φ : Test (Fin n) ℝ} (p : 0 < R) (h : ∀ x, 0 ≤ φ x) (x) : 0 ≤ spread R φ x :=
  mul_nonneg (inv_pos.2 (pow_pos p n)).le (widen_apply p.ne' φ x ▸ h _)

theorem HasHeight.le_divisor_spread (h : HasHeight a c) (l : 1 ≤ R) {φ : Test (Fin n) ℝ} (p : ∀ x, 0 ≤ φ x) :
    -(2 * cost n a * φ.sobolev (n + a) * height a c / R) ≤ divisor c (spread R φ) :=
  (abs_le.1 (h.abs_sub_tail_le l φ)).1.trans (sub_le_self _ (integral_nonneg (spread_nonneg (one_pos.trans_le l) p)))

variable (n) in
theorem exists_bumps [HasField n] : ∃ ψ : Fin (frank n) → Test (Fin n) ℝ, (∀ i, ψ i 0 = 0 ∧ ∫ x, ψ i x = 1 ∧ HasCompactSupport (ψ i) ∧ ∀ x, 0 ≤ ψ i x) ∧
    ∀ c : Chain n, IsProper c → c.IsFixed → ∃ i, ∀ R > 0, ∫ x, spread R (ψ i) x ∂tail c = 0 := by
  obtain ⟨δ, p, gap⟩ := exists_gap n
  choose φ b using fun i => exists_bump_at (u := vec (vertex n i) 0) (U := {x | ‖real x - vertex n i‖ < min δ 1})
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
  have m (i) : 0 < ∫ x, φ i x := (φ i).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (b i).compact (b i).nonneg (((b i).eq_one rfl).trans_ne one_ne_zero)
  refine ⟨fun i => (∫ x, φ i x)⁻¹ • φ i, fun i => ⟨?_, by simp [integral_const_mul, (m i).ne'], (b i).compact.mul_left, fun x => mul_nonneg (inv_pos.2 (m i)).le ((b i).nonneg x)⟩, fun c h f => ?_⟩
  · simp [(b i).eq_zero (x := 0) (by simp [vertex])]
  obtain ⟨i, gap⟩ := gap c h f
  refine ⟨i, fun R o => integral_eq_zero_of_ae (h.ae_tail.mono fun x ⟨s, A, m⟩ => ?_)⟩
  simp [spread, widen_apply o.ne', (b i).eq_zero (x := vec (R⁻¹ • real x) (finite x)) (inf_le_of_left_le (gap s A x m _)).not_gt]

end FormsAsCovers.Blur.Hodge
