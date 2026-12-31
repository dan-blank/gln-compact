import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Value
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.HeckeSeries

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open NumberField Classical WithZero Flip
open HeckeSeries₂ hiding term coef val_eq

section
variable {K : Type} [Field K] [NumberField K] (P : Set (Pl K)) (S S' : Finset (Pl K)) (a : Pl K →₀ ℤ)

def un (x : K) : Kˣ := if h : x = 0 then 1 else .mk0 x h

@[simp] theorem toUnit_val₃ (x : Kˣ) : un x.1 = x := by simp [un]

end

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (P : Set (Pl K)) (S : Finset (Pl K)) (a : Pl K →₀ ℤ)

variable {P S}

variable {η} [IsTotallyComplex K] {κ : (K →+* ℂ) → ℤ} (al : LocalCoefficients.Alg η κ) (unr : ∀ v ∉ S, η.Unr v)
include al unr

end ArtinSoluble.C.Zeta.TateFactors
