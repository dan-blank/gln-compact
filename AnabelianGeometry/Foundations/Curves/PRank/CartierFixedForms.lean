import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

namespace PadicSections
namespace G

noncomputable section
open PadicSections.B PadicSections.O

variable (k F : Type) [Field k] [Field F] [Algebra k F]

variable {k F}

def rhZ (l : ℕ) (i : ℤ) : ℤ := (2 * i + l) / (2 * l)

theorem rhZ_zero (l : ℕ) : rhZ l 0 = 0 := by
  unfold rhZ
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp
  · simp only [mul_zero, zero_add]
    exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)

def divisorMapRh (l : ℕ) (D : HDiv k F) : HDiv k F := D.mapRange (rhZ l) (rhZ_zero l)

def Ord (l : ℕ) (BB Df : HDiv k F) : Prop :=
  ∀ j : ℤ, ¬ (l : ℤ) ∣ j → LSp (BB + divisorMapRh l (j • Df)) = ⊥

def FormDivIs (ω : KaehlerDifferential k F) (Z : HDiv k F) : Prop :=
  ∀ E : HDiv k F, FormIn E ω ↔ 0 ≤ Z + E

structure KummerCyclicCover (l : ℕ) (E : Type) [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] where
  y : E
  f : F
  pow : y ^ l = algebraMap F E f
  gen : Algebra.adjoin F {y} = ⊤
  deg : Module.finrank F E = l

end

end G
end PadicSections
