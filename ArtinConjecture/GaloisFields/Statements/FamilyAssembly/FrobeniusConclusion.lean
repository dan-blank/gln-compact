import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilyFrobeniusConclusion
open ArtinGalois.Fam

def XFrobF : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems ∧ ArtinGalois.Fam.F8_cen.Frob
end ArtinGalois.Fam.FamilyFrobeniusConclusion
