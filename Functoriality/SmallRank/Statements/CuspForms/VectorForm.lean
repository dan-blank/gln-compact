import Mathlib

open NumberField IsDedekindDomain MeasureTheory Polynomial

noncomputable section
namespace UnitaryCuspidalRepresentation

abbrev Fin' (K : Type) [Field K] := HeightOneSpectrum (𝓞 K)
abbrev 𝔸 (K : Type) [Field K] [NumberField K] := AdeleRing (𝓞 K) K
abbrev AdelicGL₃ (n : ℕ) (K : Type) [Field K] [NumberField K] := GL (Fin n) (𝔸 K)

section Defs
variable {n : ℕ} {K : Type} [Field K] [NumberField K]

instance instMeasurableSpaceGA : MeasurableSpace (AdelicGL₃ n K) := borel _

def adeleProjFinitePlace (v : Fin' K) : 𝔸 K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (fun w : Fin' K => w.adicCompletion K)
    (B := fun w => w.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v).comp
    (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

def adeleProjInfinitePlace (v : InfinitePlace K) : 𝔸 K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

end Defs

end UnitaryCuspidalRepresentation
