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

theorem eventually_inf (ρ : flow Λ →ₜ* Y) (lie : Y.Lie) : ∀ᶠ 𝔭 in cofinite, ∀ U, Unramified 𝔭 U → Unramified 𝔭 (U ⊓ ρ.ker) := by
  obtain ⟨_, π, l, t, -⟩ := exists_through Λ.isOpen ρ Λ.cls lie lie_ideleClasses
  refine eventually_primesAbove.1 ((LanglandsGroupTheory.eventually_unramified N π l).mono fun q un 𝔭 b U ⟨p, _, _, x, a, l, f, h⟩ => ?_)
  obtain rfl := eq_of_primesAbove a b
  exact ⟨p, _, _, x, a, l, f, fun w m z => ⟨h w m z, (t 1 _ ((map_one π).trans (un x l _ m z).symm)).2.trans (map_one ρ)⟩⟩

end FormsAsCovers.Close.Hermite
