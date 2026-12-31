import ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.sm2_L3
open ArtinGalois.SmallHeckeOperators NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem countable_finitePlaces₄ : Countable (RamanujanSelberg.Pl K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance
  haveI : Countable (𝓞 K) := (RingOfIntegers.coe_injective).countable
  haveI : Countable (Ideal (𝓞 K)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 K) => Ideal.span (s : Set (𝓞 K)))
      fun I => (IsNoetherian.noetherian I)
  exact Function.Injective.countable (f := fun w : RamanujanSelberg.Pl K => w.asIdeal)
    fun a b h => IsDedekindDomain.HeightOneSpectrum.ext h

end ArtinGaloisProofs.sm2_L3
