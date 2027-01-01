import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CharacterEulerFactors
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedFunctions
import GaussianModel.MaassForms.Reduction.Primes.LargePrimes
import GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import GaussianModel.MaassForms.Congruence.Isogenies.Covers.Defs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter Decomposition
open Maass.Legs (CoverPoint Restricts)
open Maass.Reduction.Primes (IsOver)
open Maass.Congruence (SameCover)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow}
  {N : Cover Θ Z} {W : Weil Z} {f : Z' →ₜ* Z}

def Artin.IsEuler (A : Artin Z F) (N : Cover Θ Z) : Prop := ∀ χ : Ideles.Class F →ₜ* Circle, ∀ᶠ p : Nat.Primes in cofinite,
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] (x : CoverPoint N Ω), IsOver x p → ∀ j > 0, ∀ z ∈ x.periods, Z.pos z = (j : ℕ) * Real.log p →
    Real.log p * ind A (χ ·) z = ∑ x ∈ HeckeCharacters₂.powers F (p ^ j), Real.log (Ideles.pnorm x.1) * Decomposition.euler χ x.1 ^ (x.2 : ℕ)

def Weil.IsEuler (W : Weil Z) (N : Cover Θ Z) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), (W.artin i).IsEuler N

end SteinbergRankThree
