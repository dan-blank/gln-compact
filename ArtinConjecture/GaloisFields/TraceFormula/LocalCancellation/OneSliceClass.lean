import ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.GlobalProperties
import ArtinConjecture.GaloisFields.Statements.LocalKernels.AdelicToLocalBounds
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem mirabolic_lastRow_eq {x : LocalCorrespondence.LF} {r' : ℕ} {κ : x.G (r' + 1)} (h : κ ∈ ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet (r' + 1)) :
    ∀ i, κ.val (Fin.last r') i = if i = Fin.last r' then 1 else 0 := by
  intro i
  rw [h (Fin.last r') i (by simp)]
  by_cases hi : i = Fin.last r'
  · subst hi; simp
  · rw [if_neg (Ne.symm hi), if_neg hi]

theorem mem_mirabolic_of_isCompactMirabolicDatum {x : LocalCorrespondence.LF} {ψ : AddChar x.K Circle} {n : ℕ} {V₀ : Set (Matrix (Fin n) (Fin n) x.K)}
    {P0 : Subgroup (x.G n)} {ψ0 : x.G n → ℂ} (hP : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.IsCompactMirabolicDatum ψ V₀ P0 ψ0) {κ : x.G n} (hκ : κ ∈ P0) :
    κ ∈ ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet n := by
  obtain ⟨O, -, hO⟩ := hP.2.1
  have : κ ∈ (P0 : Set (x.G n)) := hκ
  rw [hO] at this
  exact this.2

theorem ae_zero' {X : Type} [MeasurableSpace X] (p : X → Prop) : ∀ᵐ x ∂(0 : Measure X), p x := by
  rw [MeasureTheory.ae_zero]; exact Filter.eventually_bot

theorem le_one_of_pow_bdd {a B : ℝ} (h : ∀ m : ℕ, a ^ m ≤ B) : a ≤ 1 := by
  by_contra ha
  push_neg at ha
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually_gt_atTop B).exists
  exact absurd (h m) (not_le.mpr hm)

theorem det_norm_one {x : LocalCorrespondence.LF} {n : ℕ} (P0 : Subgroup (x.G n)) (hc : IsCompact (P0 : Set (x.G n))) {κ : x.G n}
    (hκ : κ ∈ P0) : ‖κ.val.det‖ = 1 := by
  have hf : Continuous fun g : x.G n => ‖g.val.det‖ :=
    continuous_norm.comp (Continuous.matrix_det Units.continuous_val)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hpow : ∀ (a : x.G n), a ∈ P0 → ∀ m : ℕ, ‖a.val.det‖ ^ m ≤ B := by
    intro a ha m
    have := hB (a ^ m) (P0.pow_mem ha m)
    rw [Real.norm_of_nonneg (norm_nonneg _), Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow] at this
    exact this
  have h1 : ‖κ.val.det‖ ≤ 1 := le_one_of_pow_bdd (hpow κ hκ)
  have h2 : ‖(κ⁻¹).val.det‖ ≤ 1 := le_one_of_pow_bdd (hpow κ⁻¹ (P0.inv_mem hκ))
  have hne : ‖κ.val.det‖ ≠ 0 := norm_ne_zero_iff.mpr ((κ.isUnit.map Matrix.detMonoidHom).ne_zero)
  have hinv : ‖(κ⁻¹).val.det‖ = ‖κ.val.det‖⁻¹ := by
    have hd : (κ⁻¹).val.det = (κ.val.det)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    rw [hd, norm_inv]
  rw [hinv] at h2
  have hpos : 0 < ‖κ.val.det‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

end ArtinGaloisProofs.SliceClassKernel
