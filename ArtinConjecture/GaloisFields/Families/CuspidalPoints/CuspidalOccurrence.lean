import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
import ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import ArtinConjecture.GaloisFields.Families.CuspidalPoints.SatakeParameters
import ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
import ArtinConjecture.GaloisFields.Families.OccurringSystems.IsobaricHigherLevel
import ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
import ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
import ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import ArtinConjecture.GaloisFields.Families.CuspidalPoints.EquivariantPushforward
import ArtinConjecture.GaloisFields.Families.CuspidalPoints.LocalTranslations
import ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspidalSystemForm
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

theorem card_satake_parameter_eq_rank (Sb : RamanujanSelberg.RealIsobaricSum D.K) (hrk : Sb.rank = D.N) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (h : Sb.HasIsobaricSatakeParameters w a) :
    a.card = D.N := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [← hrk, show Multiset.card (∑ i, (b i).map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-Sb.x i) : ℝ) : ℂ)) = ∑ i, Multiset.card ((b i).map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-Sb.x i) : ℝ) : ℂ)) from Multiset.card_sum _ _]
  simp only [Multiset.card_map]
  exact Finset.sum_congr rfl fun i _ => (hb i).1

theorem diag_det_ne {w : RamanujanSelberg.Pl D.K} {d : Fin D.N → w.adicCompletion D.K} (h : ∀ a, d a ≠ 0) :
    (Matrix.diagonal d).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun a _ => h a

end ArtinGaloisProofs.CuspidalSystemForm
