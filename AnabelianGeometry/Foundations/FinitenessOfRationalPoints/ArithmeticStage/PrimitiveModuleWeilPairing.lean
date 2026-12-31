import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.VariableConclusion

open Matrix

namespace PadicSections
namespace B

section L9
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

noncomputable def L9_toΩ : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

noncomputable def PadicAlgClMatrix (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) :
    Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p) :=
  M.map L9_toΩ

end L9

end B
end PadicSections
