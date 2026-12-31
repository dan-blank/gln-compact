import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Defs
import GaussianModel.FormsAsCovers.Boundary.LowerBound.FramePlaces
import GaussianModel.FormsAsCovers.Boundary.LowerBound.InfinitePlaces
import GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph Filter Topology NumberField MeasureTheory
open Tube (position)
open Bars (Whole)
open scoped Matrix ContDiff

variable {n : ℕ} [HasField n] {P : Type} {ψ : ℝ → ℝ}

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

section
variable [RankOne n] {c : Chain n} (f : c.IsFixed)
include f

theorem summable_graph_mul [IsGauss (Fld n)] [NeZero n] (k : Continuous ψ) (s : HasCompactSupport ψ) : Summable fun σ => graph c σ * ψ σ := by
  obtain ⟨C, b⟩ := (s.mul_right (f' := fun σ => (-(σ / 2)).exp)).exists_bound_of_continuous (by fun_prop)
  exact summable_graph f (C := C) fun σ => by simpa [Real.exp_neg, mul_inv_le_iff₀, Real.exp_pos] using b σ

end

variable [IsGauss (Fld n)]

variable (P) [PairPlaces n P] [NeZero n] (two : 2 ≤ frank n) (whole : ∀ᶠ p in almost P, Whole (pair p).chain)
include two whole

end FormsAsCovers.Boundary.Long.Mirror
