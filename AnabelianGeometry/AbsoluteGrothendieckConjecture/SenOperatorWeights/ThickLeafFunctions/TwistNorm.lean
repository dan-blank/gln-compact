import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator


namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {r : Fin (m + 1) → ℝ}

theorem norm_coeff_tw (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPowerSeries.coeff I (tw γ u f)‖ = ‖MvPowerSeries.coeff I f‖ := by
  rw [GaussPointLeaf.coeff_seriesTwist, norm_mul, norm_prod, hγ]; simp [norm_pow, hu]

theorem gaussLe_seriesTwist (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) : HasGaussNormLe r (tw γ u g) K := by
  refine ⟨?_, fun I => by rw [norm_coeff_tw γ hγ u hu]; exact hg.2 I⟩
  have h1 := hg.1
  unfold MvPowerSeries.IsRestricted at h1 ⊢
  simpa only [norm_coeff_tw γ hγ u hu] using h1

end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
