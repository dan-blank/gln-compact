import GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import GaussianModel.Foundations.LargeExtensions.Splitting.CocycleSummands
import GaussianModel.Foundations.LargeExtensions.Splitting.CauchySequences
import GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Topology
open Filter hiding map comap
variable {L K : Lin} [Tensor L] [Degrees L] {ι : Type} [Finite ι]

section
variable [Tensor K] [Degrees K]

theorem mem_closure_on [Invariant K] [Complete K] {S} {Y : K.Sub ι} (o : On S Y) : Y ∈ closure {X | Bdl X ∧ On S X} :=
  Metric.mem_closure_iff.2 fun _ e => let ⟨_, _, d⟩ := Tilt.exists_step_near Y e
    ⟨_, ⟨Tilt.bundle_tilt_step .., Tilt.All.on_step _ (by simpa) _⟩, (dist_comm ..).trans_lt d⟩

end

variable (L) [Invariant L] [PreModel₂ L]

end GaussianFoundations.Splitting
