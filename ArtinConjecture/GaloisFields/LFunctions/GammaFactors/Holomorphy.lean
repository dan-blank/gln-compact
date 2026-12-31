import ArtinConjecture.GaloisFields.LFunctions.GammaFactors.UniformConstants
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

namespace ArtinGaloisProofs.GammaFactorHolomorphy₂

theorem q_pos {k : Fld} [NumberField k] (u : RamanujanSelberg.Pl k) : (0 : ℝ) < RamanujanSelberg.q u := by
  have := q_two (LocalCorrespondence.lf u)
  show (0 : ℝ) < ((LocalCorrespondence.lf u).q : ℝ)
  exact_mod_cast (by omega : 0 < (LocalCorrespondence.lf u).q)

theorem q_conj {k : Fld} [NumberField k] [IsCMField k] (u : RamanujanSelberg.Pl k) : RamanujanSelberg.q (conjOf u) = RamanujanSelberg.q u := by
  unfold RamanujanSelberg.q
  rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

end ArtinGaloisProofs.GammaFactorHolomorphy₂
