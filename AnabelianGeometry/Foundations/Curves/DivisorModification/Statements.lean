import Mathlib
import AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def IsOddCharFunctionField (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  IsAlgClosed k ∧ CharP k p ∧ p.Prime ∧ p ≠ 2 ∧ B.IsFunField k F

def GeneralReducedMember (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ g : ℤ, IsGenus k F g → ∀ G : HDiv k F, 2 * g + 1 ≤ G.deg →
    ∀ (N : ℕ) (b : Module.Basis (Fin N) k (LSp G)) (Φ : MvPolynomial (Fin N) k), Φ ≠ 0 →
    ∀ Z : Finset (HPlace k F),
    ∃ (x : Fin N → k) (E : HDiv k F), MvPolynomial.eval x Φ ≠ 0 ∧
      IsDivOf k F ((∑ i, x i • b i : LSp G) : F) E ∧
      (∀ V, (E + G) V = 0 ∨ (E + G) V = 1) ∧ ∀ V ∈ Z, (E + G) V = 0

end G
end PadicSections
