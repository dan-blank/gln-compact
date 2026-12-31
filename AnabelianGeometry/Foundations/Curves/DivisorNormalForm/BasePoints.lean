import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs
import AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.LargeDegree
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.NonspecialDivisor

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem riemannRochSpace_eq_bot_of_deg_neg (hF : IsFunField k F) {A : HDiv k F} (hA : A.deg < 0) : LSp A = ⊥ := by
  have h := V.finrank_riemannRochSpace_eq_zero_of_deg_neg₃ V.CBaseT_base K.riemann_roch_any_char hF A hA
  obtain ⟨g, hg⟩ := (V.CBaseT_base k F hF).1
  have := (hg.1 A).1
  exact Submodule.finrank_eq_zero.mp h

theorem divisor_deg_single₂ (hF : IsFunField k F) (x : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single x n) = n := by
  rw [V.CPMove_deg_single, (V.CBaseT_base k F hF).2.2.2.2.2.1 x]
  simp

end

end G
end PadicSections
