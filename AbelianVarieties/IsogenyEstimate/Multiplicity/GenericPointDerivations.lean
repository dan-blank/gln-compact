import AbelianVarieties.IsogenyEstimate.Multiplicity.MultiplicityCore
import AbelianVarieties.IsogenyEstimate.Multiplicity.DeterminantNonvanishing
import AbelianVarieties.IsogenyEstimate.Multiplicity.VectorExistence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.GenericPointDerivations

open MvPolynomial IsogenyEstimate IsogenyEstimate.M IsogenyEstimate.E IsogenyEstimate.G IntermediateField IsogenyEstimate.M.MatrixSeries

noncomputable section

section Gen
variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → Kf} (hG : GenPt z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

end Gen

end

end IsogenyEstimate.M.GenericPointDerivations
