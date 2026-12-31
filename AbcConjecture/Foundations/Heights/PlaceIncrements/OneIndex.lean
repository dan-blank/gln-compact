module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations
open HCone Hadamard

namespace Place
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏)

theorem dist_nu_le (y y' : Fil 𝔏) : dist (v.nu y) (v.nu y') ≤ dist y y' :=
  (v.nu_ray_laws y y').1.trans (Fil.dist_centered_le₂ v.mass_one y y')

end Place

end AbcFoundations
