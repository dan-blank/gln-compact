import ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdeal

namespace ArtinSoluble.RelFitting

variable {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {ι κ G : Type} [Fintype ι] [DecidableEq ι]
  {E : Type} [AddCommGroup E] [Module A E]

def minorIdeal (L : Set (ι → A)) : Ideal A :=
  Ideal.span {a | ∃ M : Matrix ι ι A, (∀ i, M i ∈ L) ∧ M.det = a}

def twistRels (φ : R →+* A) (d : Matrix κ ι R) (f : G → Matrix ι ι R) (η : G → A) : Set (ι → A) :=
  Set.range (fun k j => φ (d k j)) ∪
    Set.range (fun (gi : G × ι) j => η gi.1 * φ (f gi.1 gi.2 j) - if gi.2 = j then 1 else 0)

end ArtinSoluble.RelFitting
