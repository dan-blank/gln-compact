import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Detection

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Topology Multiplicative PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {s : Finset G} {U W : Subgroup G}
theorem isLocallyConstant_toZMod₄ : IsLocallyConstant (toZMod (p := p)) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => Filter.mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y m => by
  rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits, ← dist_eq_norm]; exact m
variable (fz : FZ) (pr : ProP p G) (d : Dense (Subgroup.closure (s : Set G) : Set G)) (f : IsFreeProPQuotient p (⊥ : Subgroup G))
include fz pr d f
omit pr d f
end ProPGrothendieck.SO.V
