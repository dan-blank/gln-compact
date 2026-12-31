import ArtinConjecture.GaloisFields.LFunctions.LocalValues.ProbabilityMeasure
import ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValuesSupercuspidal
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalValueIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue

theorem th_le_one (R : ℕ) : th R ≤ 1 := by
  unfold th
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (R : ℝ)]

end ArtinGaloisProofs.LocalValueIdentity
