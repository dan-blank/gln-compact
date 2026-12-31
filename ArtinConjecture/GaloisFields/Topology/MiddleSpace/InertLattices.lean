import Mathlib

set_option autoImplicit false

noncomputable section
open Matrix Pointwise NumberField
open scoped ComplexOrder
namespace ArtinGalois.MiddleSpace

variable {K : Type} [Field K] [NumberField K]

structure CMConjugation (K : Type) [Field K] where
  c : K ≃+* K
  invol : ∀ x, c (c x) = x
  ne : c ≠ RingEquiv.refl K

def h (X : CMConjugation K) (a : K) {m : ℕ} (x y : Fin m → K) : K := a * ∑ i, x i * X.c (y i)

structure Inert (X : CMConjugation K) where
  v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)
  stable : ∀ x : K, v.valuation K (X.c x) = v.valuation K x
  ϖ : K
  real : X.c ϖ = ϖ
  unif : v.valuation K ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

variable {X : CMConjugation K}

abbrev O (q : Inert X) : ValuationSubring K := (q.v.valuation K).valuationSubring

def dual (q : Inert X) (a : K) {m : ℕ} (L : Submodule (O q) (Fin m → K)) : Set (Fin m → K) :=
  {x | ∀ y ∈ L, h X a x y ∈ O q}

def act (q : Inert X) {m : ℕ} (γ : Matrix (Fin m) (Fin m) K) (L : Submodule (O q) (Fin m → K)) :
    Submodule (O q) (Fin m → K) :=
  L.map ((Matrix.mulVecLin γ).restrictScalars (O q))

def Unram (X : CMConjugation K) : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (∀ x : K, v.valuation K (X.c x) = v.valuation K x) →
    ∃ ϖ : K, X.c ϖ = ϖ ∧ v.valuation K ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

end ArtinGalois.MiddleSpace
