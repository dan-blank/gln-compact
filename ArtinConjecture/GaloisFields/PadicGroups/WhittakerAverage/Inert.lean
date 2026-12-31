import ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.LeftEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage

theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.mirabolicAverageOfNormalisation_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicAverageOfNormalisation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicAverageOfNormalisation ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicAverageSpecial
  intro hSp x D r' V₀ P0 ψ0 hPc μ0 hH σ hgen W hW
  have hPc' := hPc
  obtain ⟨hcpt, hO, hV0, hdec, hψc, hmul, hn, hU, hκ, hsupp⟩ := hPc
  set Wo := ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.characterAverageSubgroup μ0 ψ0 W with hWo
  have hmem : Wo ∈ σ.Wh D.ψ⁻¹ := mirabolicAverage_mem_whittaker_inv D hW P0 hcpt ψ0 hψc hn μ0 hH
  have hright : ∀ g, ∀ p ∈ P0, Wo (g * p) = (ψ0 p)⁻¹ * Wo g := fun g p hp =>
    mirabolicAverage_whittaker_mul_right D hW P0 ψ0 hψc hmul hn μ0 hH g p hp
  by_cases h1 : Wo 1 = 0
  · left
    have hP : ∀ mm ∈ (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet (r' + 1) : Set (x.G (r' + 1))), Wo mm = 0 := fun mm hm => by
      by_contra hne
      obtain ⟨u, hu, p, hp, e⟩ := hsupp Wo (left_eq D hmem) hright mm hm hne
      have h2 := hright 1 p hp
      rw [one_mul] at h2
      apply hne
      rw [e, left_eq D hmem u hu p, h2, h1, mul_zero, mul_zero]
    exact kirillov_injective_inv_character D σ hgen Wo hmem fun g => by rw [ev_d1_eq_apply_Mb]; exact hP _ (Mb_zero_mem_Pr g)
  · right
    obtain ⟨c, hc0, hspec⟩ := hSp x D r' V₀ P0 ψ0 hPc' σ Wo hmem hright h1
    refine ⟨c⁻¹, c • Wo, ?_, hspec, ?_⟩
    · obtain ⟨Λ, v, hΛ, e⟩ := hmem
      refine ⟨c • Λ, v, fun u hu1 hu2 b => ?_, ?_⟩
      · simp only [LinearMap.smul_apply, smul_eq_mul, hΛ u hu1 hu2 b]; ring
      · rw [e]; funext g; simp
    · rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
