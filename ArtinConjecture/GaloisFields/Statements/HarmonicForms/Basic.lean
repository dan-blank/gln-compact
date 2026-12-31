import ArtinConjecture.GaloisFields.Statements.CochainModel.HarmonicProjection
import ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def ClF {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (i : ℕ) (cl : Om D j ρi U i → HcV D U σ i) :
    Prop :=
  (∀ x, ∃ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) ∧ d i v = 0 ∧ cl v = x) ∧
  (∀ v v' (t : ℂ), (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (∀ γ, DifferentialFormsRep D j ρi U i γ v' = v') →
    d i v' = 0 → cl (t • v + v') = t • cl v + cl v') ∧
  (∀ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (cl v = 0 ↔ ∃ (k : ℕ) (u : Om D j ρi U k) (hk : k + 1 = i),
    (∀ γ, DifferentialFormsRep D j ρi U k γ u = u) ∧ (hk ▸ d k u : Om D j ρi U i) = v)) ∧
  ∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), IsDoubleCosetHeckeOperator₃ D U σ t φ' →
    ∀ v v' : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → IsHeckeImageCochain D U t (v : Alt D V i) (v' : Alt D V i) →
      cl v' = CohomologyEndomorphism₂ D U σ φ' i (cl v)
end ArtinGalois.HarmonicFormComparison
