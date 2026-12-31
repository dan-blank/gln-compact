import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.InertiaGradedParts

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc Fam)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance] wbR wbU wbA
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E}
section
variable {n : ℕ} (F : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p])
def functionMatrixPairs : Subalgebra ℂ_[p] (End ℂ_[p] (Y.Q → ℂ_[p]) × Matrix (Fin n) (Fin n) ℂ_[p]) where
  carrier := {z | ∀ x, z.1 (F x) = F (matrixToEndAlgHom _ n z.2 x)}
  mul_mem' a b x := by rw [Prod.fst_mul, Prod.snd_mul, map_mul, End.mul_apply, b, a]; rfl
  add_mem' a b x := by rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, b, a, ← map_add]; rfl
  algebraMap_mem' c x := (F.map_smul c x).symm.trans (congrArg F (LinearMap.congr_fun ((matrixToEndAlgHom _ n).commutes c) x).symm)
variable {F} {O : Subgroup Y.Q} (i : Function.Injective F) (w : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l)
include i w
variable (h2 : ∀ e, Z.H2 e) (sw : IsInertiaFamily 𝓦 Θ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (Z.pr.ker.map Z.κ)) (cr : IsOpenCharacteristicSubgroup O) {R : Z.E →* Matrix (Fin n) (Fin n) ℂ_[p]} {L : Z.E → Matrix (Fin n) (Fin n) ℂ_[p]} (h : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (R e⁻¹) (L e))
  (d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs F) {I} (m : I ∈ 𝓦)
include h2 sw so mo cr h d m
variable (dL : ∀ I ∈ 𝓦, ∀ e ∈ I, ∀ x, F (matrixToEndAlgHom _ n (L e) x) = lg (Z.κ e) (F x))
include dL
end
end ProPGrothendieck.SO.F
