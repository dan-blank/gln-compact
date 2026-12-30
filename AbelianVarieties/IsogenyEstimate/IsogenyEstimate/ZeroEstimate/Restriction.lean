import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.TaylorRingHom
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

section DerivationsAlong

variable {l : ℂ} (Λ : Lat l)

def dd (i : Fin 4) : DoubledPolyRing := leftXVariable i - aX i

end DerivationsAlong

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

namespace IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z MvPolynomial

noncomputable section

section Spans

variable {k : ℕ}

def IteratedPartialDerivative₂ (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def G2 (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = IteratedPartialDerivative₂ a' b' g}

end Spans

end

end IsogenyEstimate.TranscendenceArgument.DerivationWordRestriction
