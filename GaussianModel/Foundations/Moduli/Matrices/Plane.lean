import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open RealInnerProductSpace Finset
variable {F : Type} [Field F]

def point (d : F) (j : (Fˣ × F) × F) : F × F := (j.1.1 * j.2 + j.1.2 + d, j.2)

variable [Fintype F] [DecidableEq F] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (F) in
def lam : ℝ := (√(Fintype.card Fˣ))⁻¹

end GaussianFoundations.Moduli.Matrices
