import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem galOf_union {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (pi : B.HPlace ka K → Kˣ) (f T : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) (et : HE.GK K →* Rˣ)
    (h : GalOf pi f ch et) : GalOf pi (f ∪ T) ch et :=
  ⟨h.1, fun w hw hwf i hi => h.2.1 w hw (fun x hx => hwf x (Finset.mem_union_left _ hx)) i hi,
    fun x hx g hg => h.2.2 x (fun h' => hx (Finset.mem_union_left _ h')) g hg⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
