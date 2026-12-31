import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace MagnusFiltration

open Classical

abbrev SL (g : ℕ) := Fin g × Bool

def freeAlgebraWord {R : Type} [CommSemiring R] {X : Type} (e : List X) : FreeAlgebra R X :=
  (e.map (FreeAlgebra.ι R)).prod

def truncatedInvOneAdd {A : Type} [Ring A] (n : ℕ) (a : A) : A := ∑ k ∈ Finset.range n, (-a) ^ k

def truncatedSurfaceRelator (g n : ℕ) : FreeAlgebra ℤ (SL g) :=
  (List.ofFn fun i : Fin g => (1 + FreeAlgebra.ι ℤ (i, true)) * (1 + FreeAlgebra.ι ℤ (i, false)) *
    truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, true)) * truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, false))).prod

def SurfaceTruncRel (p g w n : ℕ) : FreeAlgebra ℤ (SL g) → FreeAlgebra ℤ (SL g) → Prop :=
  fun a b => (b = 0 ∧ ∃ (k : ℕ) (e : List (SL g)), n ≤ k + w * e.length ∧
    a = (p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord e) ∨ (a = truncatedSurfaceRelator g n ∧ b = 1)

abbrev SurfaceWordRing (p g w n : ℕ) : Type := RingQuot (SurfaceTruncRel p g w n)

noncomputable def SurfaceWordRing.mk (p g w n : ℕ) : FreeAlgebra ℤ (SL g) →+* SurfaceWordRing p g w n :=
  RingQuot.mkRingHom (SurfaceTruncRel p g w n)

end MagnusFiltration
end PadicSections
