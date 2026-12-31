import ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.LocalSeriesSum
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section tvk
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem ae_summable_of {X : Type} [MeasurableSpace X] {ν : Measure X} (f : ℤ → X → ℂ)
    (hi : ∀ j, Integrable (f j) ν) (hs : Summable fun j => ∫ x, ‖f j x‖ ∂ν) :
    ∀ᵐ x ∂ν, Summable fun j => ‖f j x‖ := by
  have h1 : ∫⁻ x, ∑' j, ‖f j x‖ₑ ∂ν = ∑' j, ∫⁻ x, ‖f j x‖ₑ ∂ν :=
    lintegral_tsum fun j => (hi j).1.enorm
  have h2 : ∀ j, ∫⁻ x, ‖f j x‖ₑ ∂ν = ENNReal.ofReal (∫ x, ‖f j x‖ ∂ν) := fun j =>
    (ofReal_integral_norm_eq_lintegral_enorm (hi j)).symm
  have h3 : ∑' j, ∫⁻ x, ‖f j x‖ₑ ∂ν ≠ ⊤ := by
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun x => norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  have h4 : ∀ᵐ x ∂ν, ∑' j, ‖f j x‖ₑ < ⊤ := by
    refine ae_lt_top' (AEMeasurable.ennreal_tsum fun j => (hi j).1.enorm) ?_
    rw [h1]; exact h3
  filter_upwards [h4] with x hx
  have : ∑' j, (‖f j x‖₊ : ENNReal) ≠ ⊤ := by simpa [enorm] using hx.ne
  have h5 := ENNReal.tsum_coe_ne_top_iff_summable.mp this
  simpa using NNReal.summable_coe.mpr h5
end tvk

section zero
variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem P_zero (Z : Fix k r) : (Z.P fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext g
  unfold Fix.P
  simp

theorem der_zero (l : List (LieAlgebraBasisIndex k r)) : der l (fun _ : RamanujanSelberg.G k r => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l fun _ => (0 : ℂ)) = fun _ => 0
    rw [ih]
    funext g
    unfold RamanujanSelberg.lie
    simp

theorem hecke_zero (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun _ : RamanujanSelberg.G k r => (0 : ℂ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    funext g
    unfold RamanujanSelberg.hecke
    simp

theorem integral_spectralData_zero (Z : Fix k r) (jA : ℕ) (CA : ℝ) (uniformSliceProperty : ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ),
      Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → 0 ≤ B → Z.Sob jA B w →
      (∃ ν d, Z.IsWhittakerSpectralMeasure Sg w ν d ∧ ν Set.univ ≤ ENNReal.ofReal (CA * L ^ CA * B)) ∧
      ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg w ν d → Z.IsWhittakerSpectralMeasure Sg w ν' d' → ∀ F : ArtinGalois.Pair.Dat k → ℂ, Measurable F →
        (∃ M, ∀ x, ‖F x‖ ≤ M) → ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν')
    (Sg : Finset (RamanujanSelberg.Pl k)) (hU : Z.Unr Sg) (hI : Z.InPoincareClosure Sg (fun _ => 0)) (ν : Measure (ArtinGalois.Pair.Dat k))
    (d : ArtinGalois.Pair.Dat k → ℂ) (hSM : Z.IsWhittakerSpectralMeasure Sg (fun _ => 0) ν d) (F : ArtinGalois.Pair.Dat k → ℂ) (hF : IsBoundedMeasurable₃ F) :
    ∫ x, F x * d x ∂ν = 0 := by
  have hLev : Lev 1 (fun _ : RamanujanSelberg.G k r => (0 : ℂ)) := fun _ _ _ _ => rfl
  have hSob : Z.Sob jA 0 (fun _ => (0 : ℂ)) := by
    intro l _
    rw [der_zero]
    refine ⟨continuous_const, by simp, fun _ a g => ?_⟩
    exact differentiableAt_const _
  have h0 : Z.IsWhittakerSpectralMeasure Sg (fun _ => 0) 0 (fun _ => 0) := by
    refine ⟨inferInstance, measurable_const, fun _ => by simp, by simp, fun l _ => ⟨integrable_zero_measure, ?_⟩⟩
    rw [hecke_zero]
    unfold Fix.WhittakerCoefficientAt
    simp
  have := (uniformSliceProperty Sg _ 1 0 hU hI one_pos hLev le_rfl hSob).2 ν d 0 (fun _ => 0) hSM h0 F hF.1 hF.2
  rw [this]
  simp
end zero

end ArtinGaloisProofs.SliceClassKernel
