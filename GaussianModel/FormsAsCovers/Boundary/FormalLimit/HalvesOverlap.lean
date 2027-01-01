import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.StoppingTimeDivisor
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison
import GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters
import GaussianModel.AllRanks.TestFunctions.Cutoff
import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration
import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Halves
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.Main

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open Grand Grand.Limit Grand.𝔸 Set Filter Topology MeasureTheory
open Bars (bumpMass)
open scoped Matrix
variable {n : ℕ} {P : Type} {c d e : P → Chain n} {s τ : P → ℝ} {w : ℝ}

variable [Divisors P] (U : HasUnits d) (small : ∀ {u}, Tiny d u → Small c u)

variable [HasField n]

variable (c τ) in
def Dwells : Prop := ∀ w > 0, ∀ w' > 0, ∀ φ : Test (Fin n) ℝ, (∀ x, 0 ≤ φ x) →
  ∃ (C : ℝ) (Z : P → ℝ), Small c Z ∧ halves c w φ ≤ earlyHalf c w' φ + C • τ + Z

end FormsAsCovers.Boundary.Tower
