import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.SelfDuality
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.DualPlaces

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Limit NumberField Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global Metric
open FormsAsCovers.Tube hiding fibre
open FormsAsCovers.Graph (graph band IsChains)
open FormsAsCovers.Tests.Cusp (IsTame weight)
open scoped ContDiff

variable {n m N k : ℕ} {P : Type} {σ : ℝ} {χ : ℝ → ℂ} {ψ ψ' : ℝ → ℝ}

structure IsShort (σ : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  le : ψ ≤ 1
  support : ψ.support ⊆ closedBall σ (2 / 5)

theorem IsShort.compact (h : IsShort σ ψ) : HasCompactSupport ψ := .of_support_subset_isCompact (isCompact_closedBall ..) h.support

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

variable [HasField m] [Graph.RankOne m] [IsPrincipalIdealRing (𝓞 (Fld m))]

variable [Divisors P] [NeZero m] [Graph.IsGauss (Fld m)] {S : Set P} {c : P → Chain n} {d : P → Chain m} (K : Charts S c (fun p => graph (d p)) N) (U : IsChains c) (V : IsChains d)
  (fin : ∀ p ∈ S, Graph.IsFinite (c p) ∧ Graph.IsFinite (d p)) (trop : ∀ p ∈ S, Tropical (c p) (graph (d p)))
include V fin trop

variable (tame : IsTame N φ) (l : LocallyLipschitz χ) (s : χ.support ⊆ closedBall σ (1 / 4)) (b : IsShort σ ψ)
include tame l s b

include U

end FormsAsCovers.Boundary.Long.Mirror
