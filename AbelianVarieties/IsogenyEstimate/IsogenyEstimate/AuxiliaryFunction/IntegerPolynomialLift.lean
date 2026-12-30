import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Heights
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift

open IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.A MvPolynomial

noncomputable section

abbrev IntCoordinateParameterRing : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def chi {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : IntCoordinateParameterRing →ₐ[ℤ] Pol :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (hvec l1 r j))))

end

end IsogenyEstimate.TranscendenceArgument.IntegerDerivationLift
