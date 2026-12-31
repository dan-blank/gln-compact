import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (κ : k) (w : Ω)
def scaledShift : Module.End k (k → Polynomial Ω) where
  toFun f := fun ξ => w • f (ξ + κ)
  map_add' f g := funext fun ξ => smul_add _ _ _
  map_smul' c f := funext fun ξ => show w • c • f (ξ + κ) = c • w • f (ξ + κ) from smul_comm _ _ _
end ProPGrothendieck.SO.A.U
