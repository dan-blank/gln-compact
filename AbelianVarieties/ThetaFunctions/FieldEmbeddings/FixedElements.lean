import AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexAutomorphisms

namespace AnalyticThetaSeries.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem exists_aut {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact exists_complex_aut_conjugating_embeddings f g

end AnalyticThetaSeries.K
