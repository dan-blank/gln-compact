import AbelianVarieties.IsogenyEstimate.Statement


namespace IsogenyEstimate.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

def TwoTorsionField (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance TwoTorsionField.numberField {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (TwoTorsionField W) := by
  have : FiniteDimensional K (TwoTorsionField W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (TwoTorsionField W)).injective
          to_finiteDimensional := Module.Finite.trans K (TwoTorsionField W) }

end Frames

end

end IsogenyEstimate.F
