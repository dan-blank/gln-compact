import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.W
open MulAction Multiplicative
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {G V E : Type} [Group G] [MulAction G V] [MulAction G E] (o t : E →[G] V)
variable (p) in
def gD : (V → ZMod p) →ₗ[ZMod p] E → ZMod p := LinearMap.funLeft _ _ t - LinearMap.funLeft _ _ o
variable {o t} (con : ∀ f, gD p o t f = 0 → ∀ v w, f v = f w)
include con
end ProPGrothendieck.SO.W
