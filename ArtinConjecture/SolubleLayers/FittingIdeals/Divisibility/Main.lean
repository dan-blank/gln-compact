import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.BlockMinors
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.PresentedModule
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.ArithmeticReduction
import ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.PrimitiveMeasures
import ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
namespace ArtinSoluble.R.Divides
open Setting Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {X : Slice D} [X.Principal] (C : X.LagrangianModules)
  {ℭ : Type} [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] {Z : Cplx ℭ D.GK (D.Adm X.n)} {t : Bool}
  {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing}

theorem splits_union {L : D.Layer} (h : L.Splits Q) (h' : L.Splits Q') (hd : ∀ q ∈ Q', q.w ∉ primesUnderProbes Q) :
    L.Splits (Q ∪ Q') := by
  refine ⟨fun q hq q' hq' e => ?_, Finset.forall_mem_union.2 ⟨h.split, h'.split⟩⟩
  rcases Finset.mem_union.1 hq with a | a <;> rcases Finset.mem_union.1 hq' with b | b
  · exact h.distinct q a q' b e
  · exact (hd q' b ⟨q, a, e⟩).elim
  · exact (hd q a ⟨q', b, Place.prime_eq_of_mem e ▸ Place.mem_prime_self _ _⟩).elim
  · exact h'.distinct q a q' b e

end ArtinSoluble.R.Divides
