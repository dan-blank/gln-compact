import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.Shift

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Finset ProPGrothendieck.SO.P Filter Topology Matrix
open scoped Classical
@[local simp] theorem scalar_end_apply {Y S : Type} [CommRing S] (f : S⟦X⟧) (c : Y → S⟦X⟧) : sc Y f c = f • c := rfl
@[local simp] theorem addMonoid_end_add_apply {M : Type} [AddCommGroup M] (a b : AddMonoid.End M) (c : M) : (a + b) c = a c + b c := rfl
@[local simp] theorem addMonoid_end_sub_apply {M : Type} [AddCommGroup M] (a b : AddMonoid.End M) (c : M) : (a - b) c = a c - b c := rfl
@[local simp] theorem addMonoid_end_neg_apply {M : Type} [AddCommGroup M] (a : AddMonoid.End M) (c : M) : (-a) c = -a c := rfl
end ProPGrothendieck.SO.A.U
