import ArtinConjecture.GaloisFields.Statements.SpectralMembers.LocalConjugateSelfDual
import ArtinConjecture.GaloisFields.Families.FamilyCount.Equivalence
import ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.SplitPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateSelfDualLocalIso
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.HasSobolevSmoothness

theorem pick {k : Type} [Field k] [NumberField k] {w w' : RamanujanSelberg.Pl k} (e : w' = w) {M N : ℕ} (hM hM' : M = N)
    {φ₁ φ₂ : RamanujanSelberg.G k M → ℂ} (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w') M) (h1 : ArtinGalois.Aut.Loc w' φ₁ σ) (h2 : ArtinGalois.Aut.Loc w' φ₂ σ')
    (hi : LocalCorrespondence.Irr.Iso σ σ') :
    ∃ (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) M), ArtinGalois.Aut.Loc w φ₁ σ ∧ ArtinGalois.Aut.Loc w φ₂ σ' ∧
      LocalCorrespondence.Irr.Iso (hM ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (hM' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) := by
  subst e; subst hM; exact ⟨σ, σ', h1, h2, hi⟩

theorem conjugateSelfDual_iso_at_conjugatePlace {k : Fld} [NumberField k] [IsCMField k] (hC : ArtinGalois.AutomorphicHeckeAnalysis.LocalConjSelfDuality.LocalConjSelfDual) (f : RamanujanSelberg.Form k) {u u' : RamanujanSelberg.Pl k}
    (e : conjOf u = u') (σ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf u) f.n) (σb σb' : LocalCorrespondence.Irr (LocalCorrespondence.lf u') f.n)
    (hp : ArtinGalois.Aut.Polarised f) (hne : conjOf u ≠ u) (h1 : ArtinGalois.Aut.Loc u f.φ σ) (h2 : ArtinGalois.Aut.Loc u' f.φ σb)
    (hd : σ.IsDual τ) (ht : ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData.IsConjugateTransport σb' τ) : LocalCorrespondence.Irr.Iso σb σb' := by
  subst e; exact hC k f u σ τ σb σb' hp hne h1 h2 hd ht

end ArtinGaloisProofs.ConjugateSelfDualLocalIso
