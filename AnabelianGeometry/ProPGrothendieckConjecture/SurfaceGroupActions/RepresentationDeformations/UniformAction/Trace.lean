import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismsExtend
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {N : Subgroup X.Q} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ' : κ → X.Q → ℚ_[p]} {x : κ → X.Q}
theorem vecMul_of_transformsBy (h : TransformsBy ρ φ) (e q) : (φ · q) ᵥ* ρ e = (φ · (X.κ e⁻¹ q)) := funext fun i => by
  rw [(h.2 i).2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
variable (sp : Submodule.span ℚ_[p] (Set.range φ') = leftAdditiveFunctions N ℚ_[p]) (hx : ∀ i j, φ' i (x j) = if i = j then 1 else 0)
include hx
include sp
variable [N.Normal]
end
end ProPGrothendieck.SurfaceGroupOuterActions.C
