import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Lemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ProjectorNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteDifferences.PeriodicDivisibility

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Polynomial Finset

section Multi

variable {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  {Φ : Type*} [NormedField Φ] [IsUltrametricDist Φ] [NormedAlgebra C Φ]

def congrOnCoords (q : ℕ) {g : ℕ} (a : Fin g → ℤ) (U : Finset (Fin g)) (m : Fin g → ℤ) : Prop :=
  ∀ i ∈ U, (q : ℤ) ∣ m i - a i

end Multi

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
