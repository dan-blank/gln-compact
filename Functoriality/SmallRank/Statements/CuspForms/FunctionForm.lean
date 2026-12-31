import Mathlib

open NumberField IsDedekindDomain MeasureTheory Polynomial Matrix
open scoped Classical

noncomputable section
namespace CuspidalFunctoriality

variable (K : Type) [Field K] [NumberField K]

abbrev A := AdeleRing (𝓞 K) K
abbrev G (n : ℕ) := GL (Fin n) (A K)
abbrev Fin' := HeightOneSpectrum (𝓞 K)
abbrev Place := InfinitePlace K ⊕ Fin' K

variable {K}

def prF (v : Fin' K) : A K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (fun w : Fin' K => w.adicCompletion K)
    (B := fun w : Fin' K => w.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v).comp
    (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

def prI (v : InfinitePlace K) : A K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

variable {n : ℕ}

def trivAt (n : ℕ) : Place K → Subgroup (G K n)
  | .inl v => (GeneralLinearGroup.map (prI v)).ker
  | .inr v => (GeneralLinearGroup.map (prF v)).ker

def LocalGLInAdelic (n : ℕ) (v : Place K) : Subgroup (G K n) := ⨅ (w : Place K) (_ : w ≠ v), trivAt n w

section Parts
variable (F : Type) [Field F] [NumberField F]

instance instSMulCommClassAlgEquivAlgebraicClosureRingOfIntegers : SMulCommClass (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F)
    (𝓞 (AlgebraicClosure F)) :=
  ⟨fun σ r x => by
    apply Subtype.ext
    change σ ((r • x : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) =
      ((r • (σ • x) : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F)
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ (algebraMap F _ (r : F) * (x : AlgebraicClosure F)) =
      algebraMap F _ (r : F) * σ (x : AlgebraicClosure F)
    rw [map_mul, AlgEquiv.commutes]⟩

end Parts

end CuspidalFunctoriality
