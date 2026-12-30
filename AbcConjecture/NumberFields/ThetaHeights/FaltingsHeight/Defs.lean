module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

namespace TopFormModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

def smul (m : TopFormModel L K g) (c : L) (hc : c ≠ 0) : TopFormModel L K g where
  ring := m.ring
  ring_fg := m.ring_fg
  isFractionRing := m.isFractionRing
  coord := m.coord
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := algebraMap L m.ring c * m.coeff
  coeff_ne_zero := by
    refine mul_ne_zero ?_ m.coeff_ne_zero
    intro h
    apply hc
    have h' := congrArg (fun x : m.ring => (x : K)) h
    simpa using h'

def form (m : TopFormModel L K g) : ⋀[K]^g Ω[K⁄L] :=
  (m.coeff : K) • exteriorPower.ιMulti K g fun j => KaehlerDifferential.D L K (m.coord j : K)

end TopFormModel

end AbcNumberFields.ThetaHeights
