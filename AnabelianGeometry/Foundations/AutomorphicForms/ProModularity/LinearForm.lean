import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.FiniteSystems
import AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring RealQuadraticChain EigensystemSetClause cyc AreOddMaximalIdeals Lc)

def kE (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) : ℤ_[2] →+* E := (algebraMap ℚ_[2] E).comp PadicInt.Coe.ringHom

def Tr {W W' : Subgroup (HE.GK ℚ)} (h : W' ≤ W) (r : W →* GL (Fin 2) (PadicAlgCl 2))
    {E : IntermediateField ℚ_[2] (PadicAlgCl 2)} (r' : W' →* GL (Fin 2) E) : Prop :=
  Continuous r' ∧ ∀ g : W', (∀ i j, ‖((((r' g).1 - 1) i j : E) : PadicAlgCl 2)‖ < 1) ∧ (r' g).1.det = kE E (cyc g.1) ∧
    ∃ s, IsSqrtNearOne 2 s ((r (Subgroup.inclusion h g)).1.det / cy 2 g.1) ∧
      (((r' g).1.trace : E) : PadicAlgCl 2) * s = (r (Subgroup.inclusion h g)).1.trace

def IsUnramifiedOrSpecialAt (W : Subgroup (HE.GK ℚ)) {R : Type} [CommRing R] (κ : ℤ_[2] →+* R) (r : W →* GL (Fin 2) R) (u : ValuationSubring (HE.Cl ℚ)) : Prop :=
  (∀ i : W, HE.InertAt i.1 u → r i = 1) ∨ ∃ h : GL (Fin 2) R, ∀ g : W, HE.act g.1 u = u → ∃ b : R,
    (r g : Matrix (Fin 2) (Fin 2) R) = (h : Matrix (Fin 2) (Fin 2) R) * !![1, 0; b, κ (cyc g.1)] *
      ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)

def Lo : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (r : W →* GL (Fin 2) E) (u : ValuationSubring (HE.Cl ℚ)),
  FiniteDimensional ℚ_[2] E → TwoAdicTraceWeights.IsOpenContainingConjugations W → TwoAdicTowerPoints.IsOddPlace u → Continuous r → (∀ g : W, (r g).1.det = kE E (cyc g.1)) →
  (∀ g : W, HE.act g.1 u = u → ∀ i j, ‖((((r g).1 - 1) i j : E) : PadicAlgCl 2)‖ ≤ ‖(4 : PadicAlgCl 2)‖) →
  IsUnramifiedOrSpecialAt W (kE E) r u

def S0 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl 2)), IsEisensteinTraceRep 2 W S r →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (_ : NumberField (Fx W')) (St : Finset (Ideal (𝓞 (Fx W'))))
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (r' : W' →* GL (Fin 2) E), FiniteDimensional ℚ_[2] E ∧ RealQuadraticChain W W' ∧
    Tr h r r' ∧ AreOddMaximalIdeals W' St ∧ Even (Module.finrank ℚ (Fx W')) ∧ Even #St ∧ Lc W' (kE E) St r'

def Mx : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), N ≠ 0 → 4 ∣ N → ∀ (R : Type) [CommRing R] (D : Ideal (𝓞 (Fx W)) → R),
  (∀ t : Ideal (𝓞 (Fx W)) → R, ∃! x : Ideal (𝓞 (Fx W)) → R, Mw W N D x ∧
    ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → x 𝔭 = t 𝔭) ∧
  ∀ x : Ideal (𝓞 (Fx W)) → R, Mw W N D x → (∀ 𝔪 𝔫, IsCoprime 𝔪 𝔫 → x (𝔪 * 𝔫) = x 𝔪 * x 𝔫) ∧
    (∀ A : Subring R, (∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → x 𝔭 ∈ A ∧ D 𝔭 ∈ A) → ∀ 𝔫, x 𝔫 ∈ A) ∧
    ∀ (𝔭 : Ideal (𝓞 (Fx W))) (h : ℕ), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ∃ t : R, ∀ 𝔫, x (𝔭 ^ (2 * h) * 𝔫) + D 𝔭 ^ h * x 𝔫 = t * x (𝔭 ^ h * 𝔫)

end PadicProModularity
end G
end PadicSections
