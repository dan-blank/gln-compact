import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Normality
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
open Filter IsLocalRing Function
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {G H Λ R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]
  [IsFiniteZpModule p H] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] (E : Edge p G) {E' : Edge p H} {φ : G →ₜ* H}

instance pComplete : PComplete p (E.𝔸 Λ) :=
  .of_mem (E.𝕀 Λ) (map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (E.natCast_mem_I (Λ := Λ)))

variable {E}

variable (Λ)

end ArtinSoluble.L.Edge
