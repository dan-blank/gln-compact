import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.NoetherianDescent
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa

variable {p : ℕ} {Λ B : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing B] [Algebra Λ B]

theorem LocalExt.p_mem (E : LocalExt Λ) (hp : (p : Λ) ∈ maximalIdeal Λ) : (p : E.A) ∈ maximalIdeal E.A := by
  simpa only [map_natCast] using map_nonunit (algebraMap Λ E.A) _ hp

instance [PComplete p Λ] (E : LocalExt Λ) : PComplete p E.A :=
  .of_mem (maximalIdeal E.A) (E.p_mem (PComplete.mem_maximalIdeal p Λ))

end ArtinSoluble.R.Main
