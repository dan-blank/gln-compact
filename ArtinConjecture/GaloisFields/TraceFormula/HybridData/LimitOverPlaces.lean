import ArtinConjecture.GaloisFields.TraceFormula.HybridData.FiniteChain
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.L8

section lim
variable {k : Fld} [NumberField k] [IsCMField k]

theorem lim_side {ι : Type} [SemilatticeSup ι] [Nonempty ι] {m : ℕ} (π : Fin m → Form k) (Λ : ConfigurationMeasure k) (ΛP : ι → ConfigurationMeasure k)
    (R : ι → (Fin m → ℝ) → ℂ) (F : (Fin m → ℝ) → ℂ) (L : ℂ) (hF : Continuous F) (hFc : HasCompactSupport F)
    (hRc : ∀ P, Continuous (R P)) (B : ℝ) (hB : ∀ P, ∀ t ∈ tsupport F, ‖R P t‖ ≤ B)
    (hconv : Tendsto (fun P => ∫ t, F t * R P t * Λ.d π t ∂Λ.ν π) atTop (𝓝 L))
    (htail : ∀ e > (0 : ℝ), ∃ P₀, ∀ P, P₀ ≤ P → ∀ G : (Fin m → ℝ) → ℂ, Measurable G → (∀ t, ‖G t‖ ≤ 1) →
      ‖(∫ t, G t * (ΛP P).d π t ∂(ΛP P).ν π) - ∫ t, G t * Λ.d π t ∂Λ.ν π‖ ≤ e) :
    Tendsto (fun P => ∫ t, F t * R P t * (ΛP P).d π t ∂(ΛP P).ν π) atTop (𝓝 L) := by
  obtain ⟨CF, hCF⟩ := hF.bounded_above_of_compact_support hFc
  set Bd : ℝ := max CF 0 * max B 0 + 1 with hBd
  have hBd0 : 0 < Bd := by positivity
  have hG : ∀ P t, ‖F t * R P t‖ ≤ Bd := by
    intro P t
    by_cases ht : t ∈ tsupport F
    · rw [norm_mul]
      have h1 : ‖F t‖ ≤ max CF 0 := (hCF t).trans (le_max_left _ _)
      have h2 : ‖R P t‖ ≤ max B 0 := (hB P t ht).trans (le_max_left _ _)
      have := mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      linarith
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, norm_zero]; exact hBd0.le
  have h1 : Tendsto (fun P => (∫ t, F t * R P t * (ΛP P).d π t ∂(ΛP P).ν π) - ∫ t, F t * R P t * Λ.d π t ∂Λ.ν π)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := htail (ε / (2 * Bd)) (by positivity)
    refine ⟨P₀, fun P hP => ?_⟩
    have hm : Measurable (fun t => F t * R P t / (Bd : ℂ)) := ((hF.mul (hRc P)).div_const _).measurable
    have hb : ∀ t, ‖F t * R P t / (Bd : ℂ)‖ ≤ 1 := by
      intro t
      rw [norm_div, Complex.norm_of_nonneg hBd0.le, div_le_one hBd0]
      exact hG P t
    have e := hP₀ P hP _ hm hb
    have q : ∀ Λ₀ : ConfigurationMeasure k, ∫ t, F t * R P t / (Bd : ℂ) * Λ₀.d π t ∂Λ₀.ν π =
        (∫ t, F t * R P t * Λ₀.d π t ∂Λ₀.ν π) / (Bd : ℂ) := by
      intro Λ₀
      rw [← integral_div]; congr 1; funext t; ring
    rw [q, q, ← sub_div, norm_div, Complex.norm_of_nonneg hBd0.le, div_le_iff₀ hBd0] at e
    rw [dist_zero_right]
    calc _ ≤ ε / (2 * Bd) * Bd := e
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have := h1.add hconv
  simp only [sub_add_cancel, zero_add] at this
  exact this

end lim

section data
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mvC_eq_of_agree_at (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V)
    (D D' : FiniteLocalData g n) (hA : D.AgreeAtPlace₂ D' v) : MvC T g n r M v D = MvC T g n r M v D' := by
  funext c t
  unfold MvC
  by_cases h : (places k).split v
  · rw [dif_pos h, dif_pos h]
    have e1 : D.Φs v h = D'.Φs v h := hA.1 h
    rw [e1]
  · rw [dif_neg h, dif_neg h]
    have e1 : D.Φi v h = D'.Φi v h := hA.2 h
    rw [e1]

theorem hasM_of_agree_at (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V)
    (D D' : FiniteLocalData g n) (hA : D.AgreeAtPlace₂ D' v) (hD : HasLocalMean T g n r M v D) : HasLocalMean T g n r M v D' := by
  have e1 : D.Φs v = D'.Φs v := funext hA.1
  have e2 : D.Φi v = D'.Φi v := funext hA.2
  unfold HasLocalMean at *
  rw [← e1, ← e2]
  exact hD

end data
end ArtinGaloisProofs.a12_l7n
