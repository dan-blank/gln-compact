import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses
import ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Twists
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.TwistedPoints
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.DualNumbers
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.UnitMeasures
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.InductiveStep

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix Filter
open TwistRankBound (Sp)
attribute [local irreducible] Ctx.coef deg

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions} {M B L : BundledLayer D}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq μ]

variable (L) in
def Large (n : ℕ) : Prop := enough (rk D L.U) ≤ n ∧ 2 ^ Fintype.card L.Gal * (2 * Fintype.card L.Gal + 2) ≤ n

variable (χ L) in
def Sol (g : Pair Q C.Ω) (G : Pair (Q × L.Gal) C.Ω) : Prop := ∀ t, RigidityCriterion (g t) (G t) ∧ pminor (G t) = L.poly Q χ t

end ArtinSoluble.G.Can.BundledLayer
