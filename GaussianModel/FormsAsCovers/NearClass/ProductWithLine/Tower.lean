import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs
import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Perfect
import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Slices

noncomputable section

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety Grand.Limit GaussianFoundations.Laurent FormsAsCovers.Graph Tests Filter Topology Finset
open Toric (lin)
variable {K P E : Type} [OpField K] [AddCommGroup E] {d : ℕ} [Meets d P] {M δ c : ℝ}

theorem le_of_bounded {Q : Val (E × ℚ) → ℝ} (q : IsPolytope Q) {t : ℝ} (h : ∀ υ, t * υ ≤ Q (pairVal 0 υ) + δ * |υ| + c) (υ) : t * υ ≤ Q (pairVal 0 υ) + δ * |υ| := by
  by_contra! l
  obtain ⟨n, k⟩ := exists_lt_nsmul (sub_pos.2 l) c
  have := h (n * υ)
  rw [show pairVal (0 : Val E) (n * υ) = (n : ℝ) • pairVal 0 υ from AddMonoidHom.ext fun _ => by simp [mul_left_comm], q.map_smul n.cast_nonneg, abs_mul, n.abs_cast] at this
  rw [nsmul_eq_mul] at k; linarith

@[simp] theorem band_pairVal_eq_mul_abs {t : ℚ} (p : 0 ≤ t) (G : Val E) (υ) : band (-t) t (pairVal G υ) = t * |υ| := by
  simp [abs_eq_max_neg, mul_max_of_nonneg _ _ (Rat.cast_nonneg (K := ℝ) |>.2 p), max_comm]

theorem weight_pos (x : P × ℝ) : 0 < weak x.1 + |x.2| := add_pos_of_pos_of_nonneg (weak_pos _) (abs_nonneg _)

variable {S : ℕ → Stage K P} {u v : P × ℝ → ℝ} {Q Q' : ∀ n, Val ((S n).E × ℚ) → ℝ}

namespace Tends

theorem old {D R} (h : Stage.Near S D R) : Tends S (D ∘ Prod.fst) fun n => up (R n) := ⟨fun n => isPolytope_up (h.2 n), fun ε p =>
  (h.3 ε p).mono fun _ h x => by simpa using (h x.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg x.2)) p.le)⟩

theorem zero : Tends S 0 0 := old .zero

theorem add (h : Tends S u Q) (k : Tends S v Q') : Tends S (u + v) (Q + Q') := ⟨fun n => (h.1 n).add (k.1 n), fun ε q =>
  ((h.2 _ (half_pos q)).and (k.2 _ (half_pos q))).mono fun _ h p => by have := h.1 p; have := h.2 p; dsimp; grind⟩

theorem limit (h : ∀ ε > 0, ∃ v Q, Tends S v Q ∧ ∀ x, |u x - v x| ≤ ε * (weak x.1 + |x.2|)) : ∃ Q, Tends S u Q := by
  obtain ⟨J, top, f⟩ := Tower.exists_slow (F := fun n j => ∃ Q, IsPolytope Q ∧ (0 < j → ∀ x, |Q (val (S n) x) - u x| ≤ 1 / (j + 1) * (weak x.1 + |x.2|)))
    (fun _ => ⟨0, .zero, nofun⟩) fun j => by
    obtain ⟨v, Q, k, l⟩ := h (1 / (j + 1) / 2) (by positivity)
    exact (k.2 (1 / (j + 1) / 2) (by positivity)).mono fun n m => ⟨_, k.1 n, fun _ x => (abs_sub_le _ (v x) _).trans (by linarith [m x, l x, abs_sub_comm (u x) (v x)])⟩
  choose Q q w using f
  refine ⟨Q, q, fun ε z => ?_⟩
  filter_upwards [top.eventually_gt_atTop 0, top.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z)] with n a b x
  exact (w n a x).trans (mul_le_mul_of_nonneg_right b (weight_pos x).le)

end Tends

variable [Algebra ℚ K]

variable (S) (big : ∃ D Q, Stage.Near S D Q ∧ 0 < volume (D ⊔ 0))

end FormsAsCovers.Near.Line
