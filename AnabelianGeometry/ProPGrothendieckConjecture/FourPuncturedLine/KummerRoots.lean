import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Multiplicative
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {V : ValuationSubring Ω} {s u : Ω ≃ₐ[ℚ⟮t⟯] Ω} {y w : Ω} {n : ℕ}
variable (p t) in
def primePowRoots : Set Ω := {y | ∃ m, y ^ p ^ m = t}
variable [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] (ht : Transcendental ℚ t)
include ht
end ProPGrothendieck.FourPuncturedLine
