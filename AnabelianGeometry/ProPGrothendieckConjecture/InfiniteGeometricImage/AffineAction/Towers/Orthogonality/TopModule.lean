import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.OrbitDifferences

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {Oo : Type} [Group Oo] [TopologicalSpace Oo] {V : ℕ → Subgroup Oo} {σ : MulAut Oo} {k : ℕ}
structure LaM (Γ : FloorPairingModule p Oo V σ k) (i : ℕ) (π : Y.Q → Γ.M) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (U H : Subgroup Y.Q) (u : MulAut Y.Q) : Prop where
  ad : ∀ y ∈ H, ∀ z ∈ H, π (y * z) = π y + π z
  on : ∀ m, ∃ y ∈ H, π y = m
  pD : ∀ z ∈ H, π z + Γ.D (π z) = π (u z)
  pI : ∀ y ∈ H, ∀ z ∈ H, Γ.I i (π y) (π z) = I U y z
variable {Γ : FloorPairingModule p Oo V σ k} {i : ℕ} {π : Y.Q → Γ.M} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U H : Subgroup Y.Q} {t s u : MulAut Y.Q} {L : ℂ_[p]} {Rp : Set Y.Q} {G : Subgroup (MulAut Y.Q)}
  (S : TowerLevelData₂ I U H t s u L k Rp G) (Mm : LaM Γ i π I U H u)
include S Mm
end ProPGrothendieck.SO.A.B
