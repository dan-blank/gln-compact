import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Points

namespace ArtinSoluble.G.Can
open R Charts BundledLayer Filter Finset
attribute [local irreducible] Ctx.coef

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D)

theorem BundledLayer.pushes_apply {Q H H' K : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype H'] [DecidableEq H] {φ : H' → H}
    {G' : Matrix (Q × H') (Q × H') K} {G} (h : Pushes (Prod.map id φ) G' G) (q q' x k) :
    G (q, φ x) (q', k) = ∑ y with φ y = k, G' (q, x) (q', y) := by
  simpa [sum_filter, Fintype.sum_prod_type, ite_and] using (h (q, x) (q', k)).symm

end ArtinSoluble.G.Can
