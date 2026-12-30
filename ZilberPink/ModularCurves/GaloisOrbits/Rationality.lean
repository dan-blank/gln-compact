import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.CyclicSubgroup
import ZilberPink.ModularCurves.GaloisOrbits.InvariantsTransport
import ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import ZilberPink.ModularCurves.GaloisOrbits.LegendreParameter
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

def PeriodPairOneTau (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) : PeriodPair :=
  IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ (by simpa using (show 0 < τ.im from hτ))

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators
