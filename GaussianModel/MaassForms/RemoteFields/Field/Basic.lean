import GaussianModel.MaassForms.RemoteFields.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {I J : Type} {D : PrimeDivisors L Nat.Primes} {𝒱 : Ultrafilter I} {𝒰 : Ultrafilter ℕ}
  {x : I → PrimePlace L} {A B : Set (PrimePlace L)} {n : ℕ}

namespace AvoidsNegligiblePlaceSets
variable (h : AvoidsNegligiblePlaceSets D 𝒱 x)
include h

theorem comp {𝒲 : Ultrafilter J} {f : J → I} (t : Tendsto f 𝒲 𝒱) : AvoidsNegligiblePlaceSets D 𝒲 fun j => x (f j) := h.imp fun _ k => ⟨k.1, k.2.comp t⟩

end AvoidsNegligiblePlaceSets
end Maass.Remote
