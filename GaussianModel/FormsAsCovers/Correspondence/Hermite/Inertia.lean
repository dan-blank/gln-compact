import GaussianModel.FormsAsCovers.Correspondence.Hermite.Defs
import AutomorphicForms.UnramifiedPlaces.Hermite.Main

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory
open GaussianFoundations.Ideles (Place primeClass)
open Maass.Legs (primesAbove CoverPoint eventually_primesAbove)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N F)

def incl : flow Λ →* Z := Λ.group.subtype

variable {Λ} in
theorem Unramified.mono {𝔭} {U V : Subgroup (flow Λ)} : Unramified 𝔭 U → U ≤ V → Unramified 𝔭 V :=
  fun ⟨p, _, _, x, a, l, f, h⟩ le => ⟨p, _, _, x, a, l, f, fun w m z => le (h w m z)⟩

variable [Integers.Large L]

end FormsAsCovers.Close.Hermite
