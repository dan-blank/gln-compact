import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace EigenvalueRatioUnit

def Good {Dd E : Type} [Field Dd] [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E)
    (w : ValuationSubring (HE.Cl Dd)) : Prop :=
  ∀ g, HE.FrobAt g w → HE.IsAlgebraicIntegralAt ι PP (HE.tau W g)

def Bad {Dd E : Type} [Field Dd] [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ)) (W : HE.GK Dd →* Matrix.GeneralLinearGroup (Fin 2) E) :
    Set (ValuationSubring Dd) :=
  {s | ∃ w : ValuationSubring (HE.Cl Dd), w ≠ ⊤ ∧ HE.below w = s ∧ ¬ Good ι PP W w}

end EigenvalueRatioUnit
end G
end PadicSections
