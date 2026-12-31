import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.GeneralizedEigenspaces
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.P ProPGrothendieck.SO.F Matrix Submodule
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q) (e : ℂ_[p]) {h : ℕ} (Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) (L : MulAut Y.Q → End ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]))
abbrev kU := span ℂ_[p] (L '' G)
structure IsLayerForms : Prop where
  ho : ∀ l, IsZeroExtendedHom U l ↔ ∃ v, Φ v = l
  inj : Function.Injective Φ
  ls : ∀ v, lg s (Φ v) = Φ (L s v)
  lk : ∀ k ∈ G, ∀ v, lg k (Φ v) = Φ (L k v)
  t : ∀ x y, muBilinForm _ h (L s x) y + muBilinForm _ h x (L s y) = e * muBilinForm _ h x y
  sk : ∀ N ∈ kU G L, ∀ x y, muBilinForm _ h (N x) y + muBilinForm _ h x (N y) = 0
  ad : ∀ N ∈ kU G L, kaA (L s) N ∈ kU G L
  nl : ∃ r, kU G L ^ r = ⊥
variable {G s U e Φ L}
end
variable (cg : CompactAutomorphismGroups) (ph : WeightSignsExist) (ju : NoPlaneInnerError) (pl : P.PlanesFromVectors) (jh : NoPlaneConstantMoments) (r3 : R3) (hh : ConstantMomentsOrInnerKernel)
include cg ph ju pl jh r3 hh
end ProPGrothendieck.SO.A.U
