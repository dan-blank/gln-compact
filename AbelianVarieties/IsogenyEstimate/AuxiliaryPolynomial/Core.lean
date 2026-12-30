import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights
import AbelianVarieties.IsogenyEstimate.Elimination.Derivations
import AbelianVarieties.IsogenyEstimate.Elimination.CountRational
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Count
import AbelianVarieties.IsogenyEstimate.Multiplicity.VectorExistence
import AbelianVarieties.IsogenyEstimate.Elimination.Shears
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericDerivationReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationValuationBound

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

theorem transfer {F : Type} [Field F] [CharZero F] {Kf : Type} [Field Kf] [CharZero Kf]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → IntPolynomialTenVariables} {η : Fin 10 → Kf} (hG : GenPt z δ ξ m η)
    (P : IntPolynomialTenVariables) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

end

end IsogenyEstimate.X.RelationValuationBound
