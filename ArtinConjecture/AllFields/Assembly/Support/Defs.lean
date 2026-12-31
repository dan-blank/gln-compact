import ArtinConjecture.AllFields.PatchedComplexes.Patching.Hypotheses
import ArtinConjecture.AllFields.Complexes.Statement
noncomputable section
namespace ArtinAllFields.Top
open CategoryTheory ArtinSoluble CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] {N : ℕ}

abbrev Terms (S : F.Lev) (R : Type) : Type := List (R × List ({w : F.Prime // w.place ∉ S} × ℕ))

def Terms.eval {S : F.Lev} {R A : Type} [Semiring A] (t : Terms S R) (c : R → A) (h : F.Prime → ℕ → A) : A :=
  (t.map fun a => c a.1 * (a.2.map fun w => h w.1 w.2).prod).sum

def topDeg (S : F.Lev) (N : ℕ) : ℕ := F.d * (N + 1).choose 2 - 1 + N * S.primes.card

end ArtinAllFields.Top
