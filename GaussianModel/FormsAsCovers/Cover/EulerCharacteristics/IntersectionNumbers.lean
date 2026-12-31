import GaussianModel.FormsAsCovers.Period.Shtukas
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Topology
open FormsAsCovers.Period (total)

variable {P : Type} {d : ℕ} [Meets d P] {J V u : P → ℝ} {x y : Graph.Cycle P}

variable (P) in
def null : Ideal (Graph.Cycle P) where
  carrier := {x | ∀ y, deg (x * y) = 0}
  zero_mem' := by simp
  add_mem' a b y := by simp [add_mul, a y, b y]
  smul_mem' c x a y := by rw [smul_eq_mul, mul_comm c, mul_assoc, a]

local notation "π" => Ideal.Quotient.mk (null P)

end FormsAsCovers.Cover.Thick
