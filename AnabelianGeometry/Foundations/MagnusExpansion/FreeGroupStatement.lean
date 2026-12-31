import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace MagnusFiltration

def TruncRel (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) :
    FreeAlgebra ℤ X → FreeAlgebra ℤ X → Prop :=
  fun a b => b = 0 ∧ ∃ (k : ℕ) (l : List X), n ≤ k + (l.map wt).sum ∧
    a = (p : FreeAlgebra ℤ X) ^ k * (l.map (FreeAlgebra.ι ℤ)).prod

abbrev Trunc (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) : Type := RingQuot (TruncRel p wt n)

def Trunc.X (p : ℕ) {X : Type} (wt : X → ℕ) (n : ℕ) (i : X) : Trunc p wt n :=
  RingQuot.mkRingHom (TruncRel p wt n) (FreeAlgebra.ι ℤ i)

end MagnusFiltration
end PadicSections
