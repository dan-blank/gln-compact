import Mathlib
import ArtinConjecture.GaloisFields.Statements.Hypotheses.HeckeCohomology
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def Lev (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) : Prop :=
  IsProd D U Uw ∧ S.Finite ∧ (∀ w ∉ S, Uw w = RamanujanSelberg.KO w D.N) ∧
    (∀ w, IsOpen (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) ∧ IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K)))) ∧
    ∃ w, ∀ k ∈ Uw w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1
def L1b : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : RamanujanSelberg.Form K) (Sb : RamanujanSelberg.RealIsobaricSum K), Sph f.φ →
  (∀ j, Sph (Sb.f j).φ) → 2 ≤ Sb.r → ¬ ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a → Sb.HasIsobaricSatakeParameters w a
end ArtinGalois.CuspidalCohomologyInputs
