import GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes
import GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import GaussianModel.Foundations.Motives.NumberFields.Cover.Kronecker
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Arithmetic NumberField Filter Topology
open GaussianFoundations.Ideles (Place pnorm)
open NumberField.RingOfIntegers (mapRingHom)
open scoped Classical Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {i : F →+* Qbar} {σ τ : GalQ} {p : Nat.Primes} {𝔭 𝔮 : Place F}

@[simps] def below (f : K →+* F) (𝔭 : Place F) : Place K := ⟨𝔭.asIdeal.comap (mapRingHom f), inferInstance, (exists_mem_primesAbove 𝔭).elim fun p m =>
  (Submodule.ne_bot_iff _).2 ⟨p.1, by simpa using m, mod_cast p.2.ne_zero⟩⟩

@[simp] theorem below_one : below (1 : Gal(F/ℚ)) 𝔭 = 𝔭 := rfl

instance instIsGaloisRatQbar : IsGalois ℚ Qbar := have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩; inferInstance

def bit (σ : GalQ) (b : Qbar) : ZMod 2 := if σ b = b then 0 else 1

def sign : AddChar (ZMod 2) Qbar := AddChar.zmodChar 2 neg_one_sq

variable (two : Module.finrank ℚ F = 2) (splits : ∃ᶠ p : Nat.Primes in cofinite, Splits F p) (n : ℕ)
include two splits

end Maass.Legs.ReciprocityClassField.ClassField
