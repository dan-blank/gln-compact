import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def U1_Cut : Prop :=
  ∀ u ∈ U2 p, ∀ t : ℕ, ‖u ^ t - 1‖ = ‖(t : ℤ_[p])‖ * ‖u - 1‖

end
end AbsoluteGrothendieck.SecondMomentDistributions
