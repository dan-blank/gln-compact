import AbelianVarieties.PadicPeriodBound.JetGap.Gap.CurvesWithNodes
import AbelianVarieties.PadicPeriodBound.JetGap.Gap.LevelEstimates
import AbcConjecture.Foundations.Places.HeightLaws
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

open Filter Topology Matrix Fintype MeasureTheory
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HarderNarasimhan Classical
open JetTheory hiding boxSum
variable {A : Arith} {d : Degree A} {C : ℝ}

theorem inR {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {R : ℕ} (m : IsIntegerLabel y R) : Fil.Within y R :=
  IntegerSteps.IntStep.within m.1 m.2.1 m.2.2
end PeriodBoundJetGap.Gap.Crv
