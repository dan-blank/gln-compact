import Mathlib
set_option autoImplicit false
namespace HilbertianFields
open Polynomial IntermediateField

def Hilbertian (K : Type) [Field K] : Prop :=
  ∀ (r : ℕ) (F : Finset (MvPolynomial (Fin r) K)[X]) (g : MvPolynomial (Fin r) K), g ≠ 0 →
    (∀ f ∈ F, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))).Separable) →
    ∃ a : Fin r → K, MvPolynomial.eval a g ≠ 0 ∧ ∀ f ∈ F, Irreducible (f.map (MvPolynomial.eval a))

def TiedConjugatesCriterion : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Normal K E] (M : IntermediateField K E)
  (S : Finset E), Hilbertian K → (∀ y ∈ S, y ∈ M) → (∀ d : ℕ, ∃ L : Finset E, ∀ x ∈ M, (minpoly K x).natDegree ≤ d →
    ∀ a : Gal(E/K), (∀ y ∈ L, a y = y) → (∀ c : Gal(E/K), (∃ y ∈ S, c y ≠ y) → a (c x) = c x) → a x = x) → Hilbertian M

def HilbertianFiniteOrPurelyInseparable : Prop := ∀ (K M : Type) [Field K] [Field M] [Algebra K M], Hilbertian K →
  FiniteDimensional K M ∨ IsPurelyInseparable K M → Hilbertian M

def HilbertIrreducibilityFinitelyGenerated : Prop := (∀ (K : Type) [Field K] [NumberField K], Hilbertian K) ∧
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] [Algebra.Transcendental k K], Hilbertian K

end HilbertianFields
