import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PowersInSubgroups

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {n : ℕ} (F : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p])
def operatorMatrixPairs : Subalgebra ℂ_[p] (End ℂ_[p] (Y.Q → ℂ_[p]) × Matrix (Fin n) (Fin n) ℂ_[p]) where
  carrier := {z | ∀ x, z.1 (F x) = F (z.2 *ᵥ x)}
  mul_mem' a b x := by rw [Prod.fst_mul, Prod.snd_mul, End.mul_apply, b x, a, mulVec_mulVec]
  add_mem' a b x := by rw [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, b x, a, add_mulVec, map_add]
  algebraMap_mem' c x := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {F} {O : Subgroup Y.Q} (i : ∀ x, F x = 0 → x = 0) (ho : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l) {Z : Ac Y} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (ac : ∀ e, (pb (Z.κ e), padicComplexMatrixRep ρ e⁻¹) ∈ operatorMatrixPairs F)
include i
include ho
include ac
end ProPGrothendieck.SO.F
