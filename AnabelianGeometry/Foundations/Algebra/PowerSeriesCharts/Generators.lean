import Mathlib
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical
open scoped commutatorElement

abbrev M2 (R : Type) [CommRing R] : Type := Matrix (Fin 2) (Fin 2) R
abbrev PS (σ R : Type) [CommRing R] : Type := MvPowerSeries σ R
def Un {Φ R : Type} [Group Φ] [TopologicalSpace Φ] [CommRing R] [IsLocalRing R]
    (ρ : Φ →* GL (Fin 2) R) : Prop :=
  ∀ n : ℕ, IsOpen {f : Φ | ∀ i j, ((ρ f : M2 R) - 1) i j ∈ maximalIdeal R ^ n}

end MarkedProTwoPresentation
end G
end PadicSections
