import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.FactorizableVectors
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.FactorizableProduct
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.EulerProductResidue
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.KirillovProducts
import ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Main
open NumberField MeasureTheory Filter
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open RamanujanSelberg.AdelicModelIsomorphism (e)

theorem petersson_slab_eq_prod {K : Type} [Field K] [NumberField K] {n : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K (n + 1)) (S : Finset (RankinSelbergTheory.Pl K)) :
    ∃ c : (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ) → (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ) → ℂ, ∀ C : Kind K (n + 1), C.S = S → ∀ U : Unram n S C.χ, U.IsCasselmanShalikaOutside C.W → ∀ x y : BoundedCuspFunction C,
      ∫ g in Z.D ∩ {g | 1 ≤ RankinSelbergTheory.ad (e g) ∧ RankinSelbergTheory.ad (e g) ≤ 2}, x.φ (e g) * conj (y.φ (e g)) ∂Z.μ =
        c x.w y.w * U.r * ∏ v ∈ S, AutomorphicRepresentationsGL.intN fun h => x.W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h) * conj (y.W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h)) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin (n + 1))), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨D, -, fd⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin (n + 1)))
  obtain ⟨c, hc⟩ := petersson S hμ (fd μ)
  obtain ⟨d, -, hd⟩ := exists_slab' Z μ (fd μ)
  refine ⟨fun w w' => d * c w w', fun C eq U cs x y => ?_⟩
  rw [hd (fun g => x.φ g * conj (y.φ g)) (fun γ g => by rw [x.pure.cu.inv, y.pure.cu.inv]) fun τ g => ?_, hc C eq U cs]
  · simp only [mul_assoc]
  · rw [x.cen, y.cen, map_mul, mul_mul_mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, one_mul]

variable {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L] {hS : Setting k k' L K}

end ArtinSoluble.X.A12.Norm
