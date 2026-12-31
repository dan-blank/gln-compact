import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section F

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def SL (p : ℕ) (L : Subfield k) : Prop := IsSepClosed L ∧ ∀ c : k, ∃ e : ℕ, c ^ p ^ e ∈ L

end F

end PadicSections.G.Mv
