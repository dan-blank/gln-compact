import ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
import ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.InducedBound
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGalois.FieldTowers
open DworkFamily.St (Fld)

theorem res_res {k K M : Fld} [NumberField k] [NumberField K] [NumberField M] (h : k ≤ K) (hKM : K ≤ M)
    (a : Dat k) :
    (letI := ArtinGalois.alg hKM; res M (letI := ArtinGalois.alg h; res K a)) = (letI := ArtinGalois.alg (h.trans hKM); res M a) := by
  let _ := ArtinGalois.alg h
  let _ := ArtinGalois.alg hKM
  let _ := ArtinGalois.alg (h.trans hKM)
  have hT : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext w m
  show a ((w.under (𝓞 K)).under (𝓞 k)) ((w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 k) * (w.asIdeal.inertiaDeg (𝓞 K) * m)) =
    a (w.under (𝓞 k)) (w.asIdeal.inertiaDeg (𝓞 k) * m)
  have hu : (w.under (𝓞 K)).under (𝓞 k) = w.under (𝓞 k) := by
    ext x; rfl
  have hL : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hf := Ideal.inertiaDeg_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 M) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [hu, hf, mul_assoc]

section fam
variable {F : Type} [Field F] [NumberField F]

theorem isobaric_data_of_unitary (S : RamanujanSelberg.RealIsobaricSum F) (hS : S.Unitary) : isobaricSumDatum S = fun v m => ∑ i, cuspFormDatum (S.f i) v m := by
  funext v m
  simp [isobaricSumDatum, hS _]

end fam

end ArtinGaloisProofs.e_s3
