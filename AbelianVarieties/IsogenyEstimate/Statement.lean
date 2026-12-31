import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev hgt {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

noncomputable instance decidableEq_algebraicClosure (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

end

end IsogenyEstimate
