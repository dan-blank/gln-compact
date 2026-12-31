import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.FormalSheaf
import GaussianModel.FormsAsCovers.SheafTests.TotalSpace.TorsionSplitting

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Tests.Filtration
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes CategoryTheory Limits Function
open RamanujanBound.Descent (cone coneCongr)
open RamanujanBound.Pairing

variable {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  {z : P → ℝ} {W : F.Mod Λ M} (h : F.Vanishes z) {H : Y.Convex} {D D' E : Layer z H} {a b c : Y.under H}

namespace Layer

def plus (D E : Layer z H) : Layer z H := ⟨D.g + E.g, add_nonneg D.nonneg E.nonneg, _, (add_le_add D.le.choose_spec E.le.choose_spec).trans (add_smul ..).ge⟩

instance : Preorder (Layer z H) := .lift (·.g.1)
instance instNonempty : Nonempty (Layer z H) := ⟨0, le_rfl, 0, by simp⟩
instance instIsDirectedOrder : IsDirectedOrder (Layer z H) := ⟨fun D E => ⟨D.plus E, le_add_of_nonneg_right (a := D.g.1) E.nonneg, le_add_of_nonneg_left (a := E.g.1) D.nonneg⟩⟩

end Layer

end FormsAsCovers.Tests.Filtration
