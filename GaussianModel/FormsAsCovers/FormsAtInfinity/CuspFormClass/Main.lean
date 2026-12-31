import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Tubes
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Base.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.Main
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.TemperedCuspForms
import GaussianModel.FormsAsCovers.NearClass.RealPlaces.ReductionToExpansion

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor IsGauss Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open Near.Copy (IsWhole Parts IsBases push)
open Tests.Global (mark span frames)
open Polar (large)
open scoped ContDiff Classical

variable {P Q I : Type} [Fintype I] [Divisors P] [Divisors Q] {Y : Tests.Space P} {k N : ℕ} {y₀ : ℝ}

theorem fit_of_isAtlas_of_isNarrow {F : Norm.Fibre Y} {L : Polar.Labels k P} {A : Norm.Atlas k F} {κ Z} (h : L.IsAtlas A N κ y₀) (narrow : IsNarrow A Z) (above : F.H - Z ∈ Y.Convex) :
    Fit A y₀ := ⟨h.crude, fun i => (h.domain ▸ i).2.2.2, 12, fun _ i det _ => narrow.size above i det⟩

theorem Pulls.divisor {S : Set P} {φ : P → Q} (h : Pulls S φ) {u} : IsDivisor u → IsDivisor (pull S φ u)
  | ⟨H, d⟩ => Near.Copy.isWhole.div.1 (h.dominates Near.Copy.isWhole (c := 1) (Z := H) (by simpa)).div

omit [Divisors P] [Divisors Q] in
theorem pull_mono {S : Set P} {φ : P → Q} : Monotone (pull S φ) := fun _ _ h _ => Set.indicator_le_indicator (h _)

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n] {pr : P → Pair n} {S : Set P} {φ : P → Q} {c : Q → _}

end FormsAsCovers.Infinity.True
