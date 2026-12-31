import GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BandPoles
import GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.Tube
import GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.PatchDivisor

noncomputable section

namespace FormsAsCovers.Infinity.Pole
open Grand Grand.Limit Real Set Filter Topology NumberField
open FormsAsCovers.Graph hiding seen
open FormsAsCovers.Tests.Flat (IsUnits Label std seen mem_div_iff)
open FormsAsCovers.Tests.Global (space)
open FormsAsCovers.Tube (view)
open Deep (Sits Finds)
open scoped ContDiff

variable {n : ℕ} {P : Type}

def cutOff (F W : P → ℝ) (p : P) : ℝ := max (min (F p - W p) (3 * W p)) 0

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {ψ : ℝ → ℝ}

theorem IsOrder.isUnder [RankOne n] {c : Chain n} {M W X} (h : IsOrder c ψ M W) (f : c.IsFixed) (le : ∀ σ, ψ σ ≤ if |σ| ≤ 1 / 5 then 1 else 0)
    (strict : X ≤ W - M * (c.z + c.mirror.z)) : IsUnder c X := by
  refine ⟨fun {σ} near ne => ?_, fun q pos => ?_⟩
  · have z := isFinite_of_graph f ne
    refine le_trans (by simpa [z.1, z.2] using strict) (hasSum_le (fun s => ?_) (h.1 z) (hasSum_ite_eq σ (graph c σ)))
    refine (mul_le_mul_of_nonneg_left (le s) (graph_nonneg ..)).trans ?_
    obtain rfl | e := eq_or_ne s σ
    · simp only [near, ite_true, mul_one, le_rfl]
    rw [ite_eq_right e, mul_boole]
    exact (ite_eq_right_iff.2 fun l => by_contra fun a => e (GraphBandOrders.graph_apart f a ne (by linarith [abs_sub s σ]))).le
  have := mul_le_mul_of_nonneg_left (le (spot c)) (depth_nonneg c)
  replace h := le_of_abs_le (h.2 q)
  split_ifs at this with near
  swap; · linarith
  have z := q.2.choose_spec.z_pos
  refine ⟨by linarith, (div_le_iff₀ z).1 ?_⟩
  calc _ ≤ exp (spot c) := (le_mul_of_one_le_right (div_nonneg c.mirror.z_nonneg z.le) (le_add_of_nonneg_right (sq_nonneg _))).trans (le_exp_log _)
    _ ≤ _ := by grw [le_of_abs_le near, exp_bound_div_one_sub_of_interval] <;> norm_num

variable [PairPlaces n P] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)

include hi two

end FormsAsCovers.Infinity.Pole
