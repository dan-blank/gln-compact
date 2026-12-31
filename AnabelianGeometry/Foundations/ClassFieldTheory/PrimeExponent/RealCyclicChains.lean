import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Shifts
import AnabelianGeometry.Foundations.AutomorphicForms.HilbertModularity.NarrowClassRepresentatives

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring IsMultiplicativeSystem EigensystemSetClause)
open PadicProModularity (IsEisensteinTraceRep IsProModularOver HasIntegralTraceBounds IsModularOfWeight₂ HasAssociatedEigensystem)
open scoped commutatorElement

inductive RealCyclicPrimeChain : Subgroup (HE.GK ℚ) → Subgroup (HE.GK ℚ) → Prop
  | refl (W : Subgroup (HE.GK ℚ)) : RealCyclicPrimeChain W W
  | step {W W' W'' : Subgroup (HE.GK ℚ)} : RealCyclicPrimeChain W W' → W'' ≤ W' → (W''.subgroupOf W').Normal →
      (W''.relIndex W').Prime → TwoAdicTraceWeights.IsOpenContainingConjugations W'' → RealCyclicPrimeChain W W''

variable (l : ℕ) [Fact l.Prime]

def IsPlaceAwayFromPrime (u : ValuationSubring (HE.Cl ℚ)) : Prop := u ≠ ⊤ ∧ u.valuation (l : HE.Cl ℚ) = 1

def cyc (g : HE.GK ℚ) : ℤ_[l] := (cyclotomicCharacter (HE.Cl ℚ) l g.toRingEquiv : ℤ_[l])

def AreMaximalAwayFromPrime (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) : Prop :=
  ∀ 𝔮 ∈ St, 𝔮.IsMaximal ∧ (l : 𝓞 (Fx W)) ∉ 𝔮

def Lc (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] {R : Type} [CommRing R] (κ : ℤ_[l] →+* R)
    (St : Finset (Ideal (𝓞 (Fx W)))) (r : W →* GL (Fin 2) R) : Prop :=
  (∀ g : W, (r g : Matrix (Fin 2) (Fin 2) R).det = κ (cyc l g.1)) ∧
    ∀ u, IsPlaceAwayFromPrime l u → (pu W u ∉ St → ∀ i : W, HE.InertAt i.1 u → r i = 1) ∧
      (pu W u ∈ St → ∃ h : GL (Fin 2) R, ∀ g : W, HE.act g.1 u = u → ∃ b : R,
        (r g : Matrix (Fin 2) (Fin 2) R) =
          (h : Matrix (Fin 2) (Fin 2) R) * !![1, 0; b, κ (cyc l g.1)] *
            ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))

def ac (W : Subgroup (HE.GK ℚ)) (κ : HilbertQuasimodularForms.T (Fx W) → Matrix (Fin 2) (Fin 2) (PadicAlgCl l)) :
    MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl l) →ₐ[PadicAlgCl l]
      MvPolynomial (HilbertQuasimodularForms.T (Fx W) × Fin 2) (PadicAlgCl l) :=
  MvPolynomial.aeval fun v => ∑ j, κ v.1 v.2 j • MvPolynomial.X (v.1, j)

def N1 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j2 : Qb →+* PadicAlgCl l)
  (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → AreMaximalAwayFromPrime l W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → 4 * l ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) →
  ∃ (b : ℕ) (c C : ℝ) (M : Ideal (𝓞 (Fx W)) → ℕ), 1 ≤ b ∧ 0 < c ∧ (∀ 𝔞, M 𝔞 ≠ 0) ∧
    ∀ d : ℕ, 1 ≤ d → ∃ X Y : Finset (Ideal (𝓞 (Fx W)) → Qb), X ⊆ Y ∧
      c * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W)) ≤ #X ∧
      (#Y : ℝ) ≤ C * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W)) ∧ EigensystemSetClause W N M d Y ∧
      ∀ x ∈ X, ∃ (E : IntermediateField ℚ_[l] (PadicAlgCl l)) (_ : FiniteDimensional ℚ_[l] E)
        (r : W →* GL (Fin 2) E), Continuous r ∧
        Lc l W ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom) St r ∧
        (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
        (∀ g : W, ‖(((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl l) - (1 + PadicProModularity.cy l g.1)‖ ^ b ≤
          ‖(l : PadicAlgCl l)‖) ∧
        ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u →
          (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl l) = j2 (x (pu W u))

def PI : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl l)),
  IsEisensteinTraceRep l W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealCyclicPrimeChain W W' ∧ IsProModularOver l W W' r

def M2 : Prop := ∀ (j : Qb →+* PadicAlgCl l) (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ))
  (r : W →* GL (Fin 2) (PadicAlgCl l)), IsEisensteinTraceRep l W S r → HasIntegralTraceBounds l j W S r 1 (fun q => 2 * Real.sqrt q) →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealCyclicPrimeChain W W' ∧ 2 ≤ Module.finrank ℚ (Fx W') ∧ HasAssociatedEigensystem l j W W' r

end PrimeExponentGaloisCohomology
end G
end PadicSections
