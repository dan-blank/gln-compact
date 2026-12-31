import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenSeries
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.LagrangeInterpolation
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.IsolatingDivisor
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Statement
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.TubeBounds
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.SingleGraphTest
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.FinitePlaces
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main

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

variable {P Q : Type} {Y : Tests.Space P} {k : ℕ} {y₀ η : ℝ} {z τ σ V W : P → ℝ}

variable [Divisors P] [Divisors Q] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] (pr : P → Pair n) (K : Patch.Complexify n k)

def Single.HasDet (y₀ : ℝ) (p : P) (d : ℂ) (t : ℝ) : Prop :=
  d ≠ 0 ∧ t < y₀ ∧ ∃ x, (∃ κ, Polar.HasLabel K (Tube.view (pr p).chain 1) κ x) ∧ d = detAt x ∧ t = ‖yAt x‖

variable {pr K}

variable [IsGauss (Fld n)] [NeZero n] {S : Set P} {φ : P → Q} {c : Q → _}

end FormsAsCovers.Infinity.True
