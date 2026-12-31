import Mathlib
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def kO (Om : Type) [Field Om] (p : ℕ) : Set Om := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

def IsConstantsRingBijection (p : ℕ) (kk Om : Type) [Field kk] [Field Om] (ep : Om → AlgebraicClosure kk) : Prop :=
  Set.BijOn ep (kO Om p) Set.univ ∧ ep 1 = 1 ∧
    ∀ x ∈ kO Om p, ∀ y ∈ kO Om p, ep (x + y) = ep x + ep y ∧ ep (x * y) = ep x * ep y

open Classical in
def ioT {kk : Type} [Field kk] {p : ℕ} [Fact p.Prime] {om : TeichmullerMapData kk p} {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (x : PadicAlgCl p) : ZMod l :=
  if h : x ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) then io ⟨x, h⟩ else 0

section HH

variable {p : ℕ} [Fact p.Prime] {kk K Om : Type} [Field kk] [Field K] [Field Om] [Algebra K Om]

def chi (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (g : Om ≃ₐ[K] Om) : ZMod l :=
  ioT io (om.om (ep (g y / y)))

def InO (g : Om ≃ₐ[K] Om) (w : ValuationSubring Om) : Prop :=
  (∀ a, g a ∈ w ↔ a ∈ w) ∧ ∀ a ∈ w, w.valuation (g a - a) < 1

def ContinuousModLCharacterSet (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (S' : Set (ValuationSubring K)) :
    Set ((Om ≃ₐ[K] Om) → ZMod l) :=
  {ka | (∀ g : Om ≃ₐ[K] Om, ¬ (g y = y ∧ ∀ x ∈ kO Om p, g x = x) → ka g = 0) ∧
    (∀ h₁ h₂ : Om ≃ₐ[K] Om, (h₁ y = y ∧ ∀ x ∈ kO Om p, h₁ x = x) →
      (h₂ y = y ∧ ∀ x ∈ kO Om p, h₂ x = x) → ka (h₁ * h₂) = ka h₁ + ka h₂) ∧
    (∃ E : IntermediateField K Om, FiniteDimensional K E ∧
      ∀ h : Om ≃ₐ[K] Om, (∀ x ∈ E, h x = x) → ka h = 0) ∧
    (∀ w : ValuationSubring Om, w ≠ ⊤ → w.comap (algebraMap K Om) ∉ S' →
      ∀ h : Om ≃ₐ[K] Om, InO h w → ka h = 0) ∧
    ∀ g h : Om ≃ₐ[K] Om, (∀ x ∈ kO Om p, g x = x) → (h y = y ∧ ∀ x ∈ kO Om p, h x = x) →
      ka (g * h * g⁻¹) * chi om io ep y g = ka h}

def TwistedConjugationOperator (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) :
    Module.End (ZMod l) ((Om ≃ₐ[K] Om) → ZMod l) :=
  chi om io ep y ga • LinearMap.funLeft (ZMod l) (ZMod l) (fun h => ga * h * ga⁻¹)

end HH

def KummerGaloisData (p : ℕ) (kk K Om : Type) [Field kk] [Field K] [Field Om] [Algebra K Om]
    (Q : ℕ) (b : K) (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) : Prop :=
  IsAlgClosed Om ∧ Algebra.IsAlgebraic K Om ∧ IsConstantsRingBijection p kk Om ep ∧ y ^ (Q - 1) = algebraMap K Om b ∧
    ∀ x ∈ kO Om p, ga x = x ^ Q

def CompatibleKummerGaloisData (p : ℕ) (kk K Om : Type) [Field kk] [Field K] [Field Om] [Algebra kk K] [Algebra K Om]
    (Q : ℕ) (b : K) (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) : Prop :=
  KummerGaloisData p kk K Om Q b ep y ga ∧
    ∀ x : kk, ep (algebraMap K Om (algebraMap kk K x)) = algebraMap kk (AlgebraicClosure kk) x

end LFunctionModPrime
end G
end PadicSections
