import ArtinConjecture.GaloisFields.AutomorphicForms.RieszRepresentation.ConjugateSymmetry
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.RieszContinuousBounded
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem trp_bar_eq_conj {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (g : W.K) :
    W.tracePowerAtPrime i (bar p) g = conj (W.tracePowerAtPrime i p g) := by
  by_cases h : B.split (pl p)
  · obtain ⟨e1, e2, e3⟩ := ArtinGaloisProofs.A6Poly.bar_split p h
    simp only [TowerWithFamilies.tracePowerAtPrime, e2]
    rw [e3]
    generalize hv : pl (bar p) = v
    rw [e1] at hv
    subst hv
    cases p.1.2.1 <;> simp [h]
  · rw [ArtinGaloisProofs.A6Poly.bar_inert p h]
    simp only [TowerWithFamilies.tracePowerAtPrime, h, if_false]
    have := ArtinGaloisProofs.A6Poly.trace_real h ((g (pl p)) ^ deg p)
    simp only [SubmonoidClass.coe_pow] at this
    rw [this]

end ArtinGaloisProofs.RieszContinuousBounded
