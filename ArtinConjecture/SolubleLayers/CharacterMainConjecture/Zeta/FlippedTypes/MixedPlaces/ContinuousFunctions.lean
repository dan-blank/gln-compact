import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.StrongApproximation
namespace ArtinSoluble.C.Zeta.Flip.MixedPlaces
open NumberField IsDedekindDomain Filter Topology
variable {F R : Type} [Field F] [NumberField F] [NormedField R] {Cn Po Et P : Set (Pl F)} {f : F × F → R} {v : Pl F} {p : ℕ}

def Cmp (j : F →+* R) (v : Pl F) : Prop := ∀ x y, ‖j x‖ ≤ ‖j y‖ ↔ v.valuation F x ≤ v.valuation F y

end ArtinSoluble.C.Zeta.Flip.MixedPlaces
