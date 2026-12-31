import ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.SystemExistence
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def SupercuspidalFinitenessUniform : Prop := ∀ (x : LocalCorrespondence.LF) (n e : ℕ), ∃ M : ℕ, ∀ (ω : x.Kˣ →* ℂˣ) (m : ℕ) (σ : Fin m → LocalCorrespondence.Irr x n),
  (∀ i, (σ i).SC ∧ (σ i).IsCentralCharacter ω ∧ WeilDeligneDictionary.fixed (σ i) e ≠ ⊥) → (∀ i j, (σ i).Iso (σ j) → i = j) → m ≤ M
def HFamCount : Prop := SupercuspidalFinitenessUniform → GFamCount
end ArtinGalois.BaseChangeLemmaOfInputs
