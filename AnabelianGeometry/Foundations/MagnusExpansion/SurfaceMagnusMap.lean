import AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupStatement
import AnabelianGeometry.Foundations.MagnusExpansion.SurfaceWordRing

namespace PadicSections
namespace MagnusFiltration

namespace SurfaceMagnusMaps

def Good (p g w : ℕ) {F : Type} [Group F] [TopologicalSpace F] (x : SL g → F) (n : ℕ)
    (φ : F →* (SurfaceWordRing p g w n)ˣ) : Prop :=
  IsOpen (φ.ker : Set F) ∧
    ∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)

end SurfaceMagnusMaps

end MagnusFiltration
end PadicSections
