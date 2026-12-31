import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev hgt {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def radNorm (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def radAbc (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (radNorm F t) / (Module.finrank ℚ F : ℝ)

def logRootDiscriminant (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def AbcPoly (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    hgt t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + radAbc F t + logRootDiscriminant F)

noncomputable instance decidableEq_algebraicClosure (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

end

end IsogenyEstimate
