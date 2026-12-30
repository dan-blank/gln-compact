module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Forms
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Family

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

variable {g M : ℕ}

theorem relationsAt_of_siegelVanishingWithSlope {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : SiegelVanishingWithSlope level slope)
    (hM : 0 < M) (hdvd : relationsLevel level g ∣ M) : RelationsAt g M (levelSize slope g M) := by
  obtain ⟨hpos, h4, hvan⟩ := h g
  obtain ⟨hpos', -, hvan'⟩ := h (g + 1)
  have hdM : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hdM' : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hv : SlopeVanishing g M (max 1 (slope g M)) := (hvan M hM hdM).mono (le_max_right _ _)
  have hv' : SlopeVanishing (g + 1) M (max 1 (slope (g + 1) M)) :=
    (hvan' M hM hdM').mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have h1' : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have h4M : 4 ∣ M := h4.trans hdM
  unfold levelSize
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (formRelated_thetaConstant hM hv h1 a).mono (by omega)
  · have hJ := formRelated_frameJacobian hM hv h1 f
    exact hJ.mono (by omega)
  · exact (formRelated_gradientDeterminant hM hv h1 E).mono (by omega)
  · exact (related_family hM h4M (fun a => formRelated_thetaConstant hM hv' h1' a) f c).mono (by omega)

end AbcNumberFields.ThetaHeights.Relations
