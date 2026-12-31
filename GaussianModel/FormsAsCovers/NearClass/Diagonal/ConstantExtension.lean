import GaussianModel.FormsAsCovers.NearClass.Diagonal.SymmetricCells
import GaussianModel.FormsAsCovers.NearClass.Matrices.BoundedRelations
import GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Field

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety MulOpposite
variable {K F R G : Type} [OpField K] [OpField F] [OpField R] [Consts K F] {x : F} {V : K} {Λ c : ℝ}

theorem le_excess_iff (p : 0 < Λ) : (‖V‖ - c) / Λ ≤ excess K Λ {x * emb K F V} ∅ ↔ ∀ z, ‖V * z‖ - c ≤ Λ * ‖x * emb K F (V * z)‖ := by
  have smul (a : K) (y : F) : op a • y = y * emb K F a := rfl
  refine ⟨fun h z => ?_, fun h => le_excess fun y r z l => le_of_forall_pos_le_add fun ε e => ?_⟩
  · obtain ⟨b, fill⟩ := exists_fill V z
    obtain ⟨a, r, e⟩ := exists_kernel (V - V * z * b)
    generalize a * _ = a at *
    rw [sub_mul, sub_eq_zero] at e
    have := h.trans (excess_le (y := x * emb K F (V * z)) (r := ‖a‖ / Λ) (by positivity) ((Rk_span_le_norm (x := x * emb K F V) (a := a) (Submodule.mem_sup_right <|
      (mem_ideal (y := x * emb K F (V * z))).2 ⟨emb K F (b * (1 - a)), by simpa [smul, mul_sub, mul_assoc] using congr(x * emb K F $e)⟩)).trans (by rw [mul_div_cancel₀ _ p.ne'])))
    field_simp at this; linarith
  · obtain ⟨a, small, m⟩ := exists_of_Rk_lt (r := Λ * (r + ε)) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; simpa)))
    rw [Submodule.span_empty, bot_sup_eq, smul] at m
    obtain ⟨w, e⟩ := m
    have k := h (1 - a)
    grw [show x * emb K F (V * (1 - a)) = y * w by simpa [mul_sub, mul_assoc] using e, rank_mul_le_left y] at k
    have := norm_add_le (V * (1 - a)) (V * a)
    grw [← mul_add, sub_add_cancel, mul_one, rank_mul_le_right V a] at this
    rw [div_le_iff₀ p]; linarith

end FormsAsCovers.Near.Diagonal
