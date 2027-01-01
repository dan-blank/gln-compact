import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
import ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
import ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainModelHeckeStable₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem rightTranslate_mem_span₂ {K : Type} [Field K] [NumberField K] {n : ℕ} {φ χ : RamanujanSelberg.G K n → ℂ} (hχ : χ ∈ ArtinGalois.Aut.SatakeSpan φ)
    (h : RamanujanSelberg.G K n) : (fun g => χ (g * h)) ∈ ArtinGalois.Aut.SatakeSpan φ := by
  suffices e : ArtinGalois.Aut.SatakeSpan φ ≤ (ArtinGalois.Aut.SatakeSpan φ).comap (LinearMap.funLeft ℂ ℂ (fun g : RamanujanSelberg.G K n => g * h)) from e hχ
  refine Submodule.span_le.2 ?_
  rintro ψ ⟨hs, hc, hsat⟩
  refine Submodule.subset_span ⟨hs, ArtinGaloisProofs.EllipticFormTranslates.cusp_tr hc h, ?_⟩
  filter_upwards [hsat, ArtinGaloisProofs.EllipticFormTranslates.eventually_localComponent_mem_integral h] with v hv hk a ha using ArtinGaloisProofs.EllipticFormTranslates.sat_tr (hv a ha) h hk

variable {B : Base} (D : Datum B)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}

end ArtinGaloisProofs.CochainModelHeckeStable₂
