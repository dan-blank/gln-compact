import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
open Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def U1_Cut : Prop :=
  ∀ u ∈ U2 p, ∀ t : ℕ, ‖u ^ t - 1‖ = ‖(t : ℤ_[p])‖ * ‖u - 1‖

def AuxiliaryLinearStatement : Prop :=
  ∀ (ι : Type) (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p]),
    (∀ v ∈ S, v ∈ U2 p) → aeval Φ (∏ v ∈ S, (X - C v)) = 0 →
    ∃ e : ℕ, ∀ (n : ℕ) (x : Lat p ι) (i : ι), ‖(Φ ^ p ^ (e + n)) x i - x i‖ ≤ InvPrimePow₂ p (n + 1)

end
end AbsoluteGrothendieck.SecondMomentDistributions
