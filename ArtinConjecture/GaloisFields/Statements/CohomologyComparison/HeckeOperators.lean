import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems

def IsThTw {x : LocalCorrespondence.LF} {n : ℕ} (σ σ' : LocalCorrespondence.Irr x n) : Prop :=
  ∃ e : σ'.V ≃ₗ[ℂ] σ.V, ∀ g v, e (σ'.π g v) = σ.π (inverseTransposeHom₄ g) (e v)
end ArtinGalois.Fam
