import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
open Module

abbrev Pf : Type := {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤}
abbrev D (W : Subgroup (HE.GK ℚ)) (u : Pf) : Subgroup W := CharactersAndValuations.D W (Sum.inl u)
abbrev InertiaInDecomposition (W : Subgroup (HE.GK ℚ)) (u : Pf) : Set (D W u) := CharactersAndValuations.InertiaSet₂ W (Sum.inl u)
abbrev SO (W : Subgroup (HE.GK ℚ)) (u v : Pf) : Prop := CharactersAndValuations.SO W (Sum.inl u) (Sum.inl v)
def IsOffPlaceOrbits (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) (u : Pf) : Prop := ∀ v ∈ S, ¬ SO W v u
variable (l : ℕ) [Fact l.Prime]

def om (g : HE.GK ℚ) : ZMod l := PadicInt.toZMod (cyc l g)
def CyclotomicCharacterKernel₂ (W : Subgroup (HE.GK ℚ)) : Subgroup W := Subgroup.closure {g : W | om l g.1 = 1}
def MaximalPrimePowerQuotientKernel (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ U ≤ CyclotomicCharacterKernel₂ l W ∧ (∃ m : ℕ, U.relIndex (CyclotomicCharacterKernel₂ l W) = l ^ m) ∧
    ∀ u, IsOffPlaceOrbits W S u → ∀ g ∈ InertiaInDecomposition W u, (g : W) ∈ U), U
instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) (S : Finset Pf) : (MaximalPrimePowerQuotientKernel l W S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1
end PrimeExponentGaloisCohomology
end G
end PadicSections
