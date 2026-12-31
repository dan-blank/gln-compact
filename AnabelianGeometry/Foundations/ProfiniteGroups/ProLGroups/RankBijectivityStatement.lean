import Mathlib
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections.G

def GenModLHom (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G) : Type :=
  {φ : U →* Multiplicative (ZMod l) // IsOpen (φ.ker : Set U)}

end PadicSections.G
