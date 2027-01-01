import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.StoppingTimeDivisor
import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FiniteTubes
import GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory Half
open FormsAsCovers.Tube hiding fibre
open scoped Matrix
variable {n D M N Q : ℕ} {c : Chain n} {a : GL (Fin n) 𝔸} {R w t s δ : ℝ} {x y : Fin n → 𝔸} {v : Fin n → ℤ} {φ : Test (Fin n) ℝ}

variable (D R) in
structure Tame (a : GL (Fin n) 𝔸) : Prop where
  int {x : Fin n → 𝔸} : finite x ∈ lattice (Fin n) 1 → finite (D • a.1 *ᵥ x) ∈ lattice (Fin n) 1
  le (x : Fin n → 𝔸) : ‖real (a.1 *ᵥ x)‖ ≤ R * ‖real x‖

end FormsAsCovers.Boundary.FinitePlaceVanishing
