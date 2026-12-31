import Mathlib
import ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactReciprocity
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
import Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.TopJ
open DworkFamily.St ArtinGalois.Top ArtinGalois.TopX
def EmbeddingInAlgebraicClosure : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  ∃ (k k' : Fld) (_ : NumberField k) (_ : NumberField k') (_ : k ≤ k') (e : F ≃+* k) (e' : K ≃+* k'),
    (∀ x, ((e' (algebraMap F K x) : k') : Qb) = ((e x : k) : Qb)) ∧
    (IsGalois ℚ F → GalQ k) ∧ (IsGalois ℚ K → GalQ k')
end ArtinGalois.TopJ
