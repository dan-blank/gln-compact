import ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.FactorisationDefs
import ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.WhittakerDensities
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section lift
variable {k : Fld} [NumberField k] [IsCMField k]

omit [IsCMField k] in
theorem lift_mul {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ) (c : ℂ)
    (x : ArtinGalois.Pair.Dat k) : lift Sg π (fun t => c * F t) x = c * lift Sg π F x := by
  unfold lift
  rw [mul_finsum_mem]
  refine finsum_mem_congr rfl fun t _ => ?_
  ring

theorem lift_bound {m r : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ)
    (C B : ℝ) (hB : ∀ t, ‖G t‖ ≤ B) (hB0 : 0 ≤ B)
    (hC : ∀ (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) →
      ‖lift Sg π F x‖ ≤ C) :
    ∀ x, (∃ S, IsDatumOfIsobaricSum Sg r S x) → ‖lift Sg π G x‖ ≤ (B + 1) * C := by
  rintro x ⟨S, hS⟩
  have hB1 : (0 : ℝ) < B + 1 := by linarith
  have e : G = fun t => ((B + 1 : ℝ) : ℂ) * (((B + 1 : ℝ) : ℂ)⁻¹ * G t) := by
    funext t
    have : ((B + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hB1.ne'
    field_simp
  rw [e, lift_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB1.le]
  refine mul_le_mul_of_nonneg_left (hC S x hS _ fun t => ?_) hB1.le
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB1.le]
  rw [inv_mul_le_iff₀ hB1]
  linarith [hB t]

theorem lift_cut {m r : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (G : (Fin m → ℝ) → ℂ)
    (hm : Measurable (lift Sg π G)) (C B : ℝ) (hB : ∀ t, ‖G t‖ ≤ B) (hB0 : 0 ≤ B)
    (hC : ∀ (S : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg r S x → ∀ F : (Fin m → ℝ) → ℂ, (∀ t, ‖F t‖ ≤ 1) →
      ‖lift Sg π F x‖ ≤ C) :
    ∃ Fc : ArtinGalois.Pair.Dat k → ℂ, IsBoundedMeasurable₃ Fc ∧ ∀ x, (∃ S, IsDatumOfIsobaricSum Sg r S x) → Fc x = lift Sg π G x := by
  have key := lift_bound (r := r) Sg π G C B hB hB0 hC
  refine ⟨fun x => if ‖lift Sg π G x‖ ≤ (B + 1) * C then lift Sg π G x else 0, ⟨?_, ?_⟩, ?_⟩
  · exact Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const
  · refine ⟨max ((B + 1) * C) 0, fun x => ?_⟩
    dsimp only
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · simp
  · intro x hx
    simp [key x hx]
end lift

section tv
theorem integral_norm_density_le {X : Type} [MeasurableSpace X] {ν₁ ν₀ : Measure X} [IsFiniteMeasure ν₁] {d₁ k : X → ℂ}
    (hd : Measurable d₁) (hd1 : ∀ x, ‖d₁ x‖ ≤ 1) (hk : Measurable k)
    (hF : ∀ F : X → ℂ, IsBoundedMeasurable₃ F → ∫ x, F x * d₁ x ∂ν₁ = ∫ x, F x * k x ∂ν₀) :
    ∫ x, ‖k x‖ ∂ν₀ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := by
  let F : X → ℂ := fun x => if k x = 0 then 0 else (starRingEnd ℂ) (k x) / (‖k x‖ : ℂ)
  have hFm : Measurable F := by
    refine Measurable.ite (measurableSet_eq_fun hk measurable_const) measurable_const ?_
    exact ((Complex.continuous_conj.measurable).comp hk).div (Complex.measurable_ofReal.comp hk.norm)
  have hFb : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    simp only [F]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hFk : ∀ x, F x * k x = (‖k x‖ : ℂ) := by
    intro x
    simp only [F]
    split_ifs with h
    · simp [h]
    · have hn : (‖k x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
      push_cast; ring
  have e := hF F ⟨hFm, 1, hFb⟩
  simp only [hFk] at e
  have h1 : ((∫ x, ‖k x‖ ∂ν₀ : ℝ) : ℂ) = ∫ x, F x * d₁ x ∂ν₁ := by
    rw [e, integral_complex_ofReal]
  have h2 : ‖∫ x, F x * d₁ x ∂ν₁‖ ≤ ∫ x, ‖d₁ x‖ ∂ν₁ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
    · exact Filter.Eventually.of_forall fun x => norm_nonneg _
    · exact (Integrable.of_bound (μ := ν₁) hd.norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hd1 x))
    · exact Filter.Eventually.of_forall fun x => by
        dsimp only; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hFb x)
  have h3 : ∫ x, ‖k x‖ ∂ν₀ ≤ ‖((∫ x, ‖k x‖ ∂ν₀ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]; exact Real.le_norm_self _
  rw [h1] at h3
  exact h3.trans h2
end tv

end ArtinGaloisProofs.SliceClassKernel
