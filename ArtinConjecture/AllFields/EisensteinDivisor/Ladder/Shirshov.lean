import Mathlib
import ArtinConjecture.AllFieldsProofs.BaseChange.Shirshov.Trace
namespace ArtinAllFields.EisensteinLadder

theorem trace_mem_closure (r N : ℕ) : ∃ L : ℕ, ∀ {R : Type} [CommRing R] (y : Fin r → Matrix (Fin N) (Fin N) R)
    (w : List (Fin r)), (w.map y).prod.trace ∈
      Subring.closure {c | ∃ (v : List (Fin r)) (i : ℕ), v.length ≤ L ∧ i ≤ N ∧ c = (v.map y).prod.charpolyRev.coeff i} :=
  ArtinAllFieldsProofs.ShirshovLemma.trace_mem r N

end ArtinAllFields.EisensteinLadder
