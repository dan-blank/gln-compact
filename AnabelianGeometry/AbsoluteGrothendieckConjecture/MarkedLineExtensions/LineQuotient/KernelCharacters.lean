import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.QuotientGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.RationalFunctionGaloisGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverStatement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {m : ℕ} {y : Fin (m + 2) → K} {ε : ℕ+ → Ω}
  {O : Fin (m + 2) → ValuationSubring Ω} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)} {OI : ValuationSubring Ω}
  {νI : Ω ≃ₐ[RatFunc K] Ω}

def nv (ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)) (νI : Ω ≃ₐ[RatFunc K] Ω) : Fin (m + 3) → (Ω ≃ₐ[RatFunc K] Ω) :=
  Fin.lastCases νI ν

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
