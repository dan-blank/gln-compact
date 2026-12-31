import GaussianModel.FormsAsCovers.Correspondence.CharacterMeans

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter Topology MeasureTheory
open GaussianFoundations.Zeros (haar)
open GaussianFoundations.Ideles (Place pnorm DegOne)
open scoped BoundedContinuousFunction
variable {F : Type} [Field F] [NumberField F] {Z : Flow} {Fr : DegOne F → Z} {b : Place F → ℝ} {φ : Z → ℝ} {B : ℝ}

namespace Weights
variable (w : Weights)

theorem tendsto_position (j : Fin w.m) : Tendsto (fun L : ℝ => (j.1 + 1) * L) atTop atTop := tendsto_id.const_mul_atTop (by positivity)

theorem small {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ L (a : Fin w.m → ℝ), (∀ j, |a j| ≤ δ) → |∑ j, w.c L j * a j| < ε := by
  obtain ⟨C, le⟩ := w.bounded
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (w.m * C)
  refine ⟨δ, p, fun L a h => ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ (C * δ) fun j _ => ?_)).trans_lt (by simpa [mul_assoc] using l)⟩
  exact abs_mul (w.c L j) _ ▸ mul_le_mul (le L j) (h j) (abs_nonneg _) ((abs_nonneg _).trans (le L j))

theorem tendsto {f : ℝ → ℝ} {r} (t : Tendsto f atTop (𝓝 r)) : Tendsto (fun L => ∑ j, w.c L j * f ((j.1 + 1) * L)) atTop (𝓝 r) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, p, h⟩ := w.small e
  filter_upwards [eventually_all.2 fun j => Metric.tendsto_nhds.1 (t.comp (w.tendsto_position j)) δ p] with L l
  simpa [mul_sub, ← Finset.sum_mul, w.sum, Real.dist_eq] using h L _ fun j => (l j).le

end Weights

def Persists (b : Place F → ℝ) : Prop := ∃ y m : ℝ, 1 ≤ m ∧ ∀ ⦃u⦄, Continuous u → HasCompactSupport u →
  Tendsto (fun x => window (fun v : DegOne F => b v) u x + window (fun v : DegOne F => b v) u (x + y)) atTop (𝓝 (m * ∫ t, u t))

end FormsAsCovers.Close
