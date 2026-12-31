import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime]
theorem mem_closed_subgroup_of_generators_mem₃ {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {h : ℕ} {x : Fin h ⊕ Fin h → U} (s : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (D : Subgroup U) (c : IsClosed (D : Set U)) (m : ∀ i, x i ∈ D) (y) : y ∈ D := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  refine SurfaceGroupOuterActions.M.mk_dense (fun N n _ => ?_) s D c (by rwa [Sum.elim_comp_inl_inr]) y
  obtain ⟨j, w⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ n⟩
  exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
end ProPGrothendieck.SO.C
