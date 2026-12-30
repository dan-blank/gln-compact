module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Grading
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def ThetaSymmetry.typeKey {M : ℕ} (Γ : ThetaSymmetry g M) : Equiv.Perm (Characteristic g M) ×
    (Characteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.gradientExponent : ZMod (8 * M ^ 2)),
    (Γ.volumeExponent : ZMod (8 * M ^ 2)))

end AbcNumberFields.ThetaHeights
