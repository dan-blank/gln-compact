import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.Evaluation

namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open Matrix
variable {K : Type} [Field K]

theorem pt_dual_vecs {R m : ℕ} (a : Fin m → Fin R → K) (ha : ∀ c : Fin m → K, ∑ i, c i • a i = 0 → c = 0) :
    ∃ u : Fin m → Fin R → K, ∀ i l, a l ⬝ᵥ u i = if l = i then 1 else 0 := by
  let L : (Fin m → K) →ₗ[K] (Fin R → K) := Fintype.linearCombination K a
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c hc => ha c hc)
  refine ⟨fun i r => g (Pi.single r 1) i, fun i l => ?_⟩
  have h1 : g (a l) = Pi.single l 1 := by
    have := LinearMap.congr_fun hg (Pi.single l 1)
    simpa [L] using this
  have h2 : g (a l) i = a l ⬝ᵥ fun r => g (Pi.single r 1) i := by
    conv_lhs => rw [pi_eq_sum_univ' (a l)]
    simp [dotProduct]
  rw [← h2, h1, Pi.single_apply]
  simp [eq_comm]

end AbsoluteGrothendieck.WeightTowerSplitting.Pt
