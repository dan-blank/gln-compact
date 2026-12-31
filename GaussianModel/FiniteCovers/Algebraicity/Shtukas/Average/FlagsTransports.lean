import GaussianModel.FiniteCovers.Algebraicity.Shtukas.Readings.ReadingSpaces
import GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.Shtuka₂
open FiniteCoverTheory.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
open FiniteCoverTheory.Flags
namespace Average

variable {L M N : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N]

theorem dist_sq_le_d1 {y z : GaussianFoundations.Flag L} {s : ℝ} (h : y ≤ GaussianFoundations.Flag.shift z s) (k : z ≤ GaussianFoundations.Flag.shift y s) : dist y z ^ 2 ≤ s * dist₁ y z := by
  rw [← displ_second, ← differenceLaw_abs, ← integral_const_mul]
  refine integral_mono_ae (differenceLaw_sq y z) ((differenceLaw_int y z).abs.const_mul s) ?_
  have := differenceLaw_le h
  rw [← differenceLaw_rev y z] at this
  filter_upwards [differenceLaw_le k, ae_of_ae_map measurable_neg.aemeasurable this] with t a b
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (abs_le'.2 ⟨a, b⟩) (abs_nonneg t)

theorem dist_le_of_shift {y z : GaussianFoundations.Flag L} {s : ℝ} (hs : 0 ≤ s) (h : y ≤ GaussianFoundations.Flag.shift z s) (k : z ≤ GaussianFoundations.Flag.shift y s) :
    dist y z ≤ √(GaussianFoundations.rk (⊤ : L)) * s := by
  have := (dist_sq_le_d1 h k).trans (mul_le_mul_of_nonneg_left (d1_le y z) hs)
  have p : 0 ≤ √(GaussianFoundations.rk (⊤ : L)) * s := by positivity
  nlinarith

section
variable {f : GaussianFoundations.Flag.Map L M} {g : GaussianFoundations.Flag.Map L N} (hf : GaussianFoundations.Flag.Map.IsSpec f)
include hf

theorem pair_map_map (y z : GaussianFoundations.Flag L) :
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) = (‖y‖ ^ 2 + ‖z‖ ^ 2 - dist (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) ^ 2) / 2 := by
  rw [pair_eq, hf.scales.norm_sq, hf.scales.norm_sq, one_mul, one_mul]

variable (hg : GaussianFoundations.Flag.Map.IsSpec g) {y z : GaussianFoundations.Flag L}
  (le : ∀ s t, GaussianFoundations.rk (f (y s) ⊓ f (z t)) ≤ GaussianFoundations.rk (g (y s) ⊓ g (z t)))
include hg le

end

end Average
end FiniteCoverTheory.Shtuka₂
