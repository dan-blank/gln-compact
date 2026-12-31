import ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.GlobalKudlaAction
import ArtinConjecture.GaloisFields.Adeles.UnitaryGroups.QuadraticExtensionAdeles
import Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.AdelicPoissonSummation
open NumberField MeasureTheory Filter Topology Set
open ArtinGalois.UGrp ArtinGalois.GlobalWeilTheta ArtinGalois.GlobalKudlaAction
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (AdelicRowVector)
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

theorem nrm_one (χ : AddChar (AdeleRingProduct K) ℂ) (hc : Continuous χ) (hr : ∀ q, χ (φK K q) = 1) (x : AdeleRingProduct K) : ‖χ x‖ = 1 := by
  obtain ⟨C, hC, hcov⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
  obtain ⟨B, hB⟩ := (hC.image (hc.norm)).bddAbove
  have bd : ∀ y, ‖χ y‖ ≤ B := fun y => by
    obtain ⟨q, hq⟩ := hcov y
    have := hB ⟨_, hq, rfl⟩
    simpa [AddChar.map_add_eq_mul, hr] using this
  have le : ∀ y, ‖χ y‖ ≤ 1 := fun y => not_lt.1 fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have := bd (n • y)
    rw [AddChar.map_nsmul_eq_pow, norm_pow] at this
    exact (hn.trans_le this).false
  refine le_antisymm (le x) ?_
  have h1 : ‖χ x‖ * ‖χ (-x)‖ = 1 := by
    rw [← norm_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, norm_one]
  nlinarith [le (-x), norm_nonneg (χ x)]

theorem classify (χ : AddChar (AdeleRingProduct K) ℂ) (hc : Continuous χ) (hr : ∀ q, χ (φK K q) = 1) (hnt : ∃ x, χ x ≠ 1) :
    ∃ a : K, a ≠ 0 ∧ ∀ x, χ x = χK K (φK K a * x) := by
  let f : (Fin 1 → AdeleRingProduct K) → ℂ := fun x => χ (x 0)
  have fc : Continuous f := hc.comp (continuous_apply 0)
  have fp : ∀ (q : Fin 1 → K) x, f ((fun i => φK K (q i)) + x) = f x := fun q x => by
    simp [f, AddChar.map_add_eq_mul, hr]
  have : IsFiniteMeasure ((RankinSelbergTheory.μV K (Fin 1)).restrict (RankinSelbergTheory.AdelicVectorFundamentalDomain K (Fin 1))) := inferInstance
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 1 → K, ∫ u in RankinSelbergTheory.AdelicVectorFundamentalDomain K (Fin 1), f u * χK K (RankinSelbergTheory.rv ξ ⬝ᵥ u) ∂(RankinSelbergTheory.μV K (Fin 1)) ≠ 0 := by
    by_contra! h
    have z := psK.complete ((RankinSelbergTheory.μV K (Fin 1)).restrict (RankinSelbergTheory.AdelicVectorFundamentalDomain K (Fin 1))) (p := id)
      (fun g hg => hg.aestronglyMeasurable) fc fp h
    have e : ∀ u : Fin 1 → AdeleRingProduct K, f (id u) * conj (f (id u)) = 1 := fun u => by
      rw [Complex.mul_conj', show ‖f (id u)‖ = 1 from nrm_one χ hc hr _]; simp
    simp only [e] at z
    simp at z
  let g : Fin 1 → AdeleRingProduct K → ℂ := fun _ t => χ t * χK K (φK K (ξ 0) * t)
  have hg : ∀ t, g 0 t = 1 := fun t => by
    by_contra c
    apply hξ
    have hd : ∀ u : AdelicRowVector K (Fin 1), f u * χK K (RankinSelbergTheory.rv ξ ⬝ᵥ u) = g 0 (u 0) := fun u => by
      simp [f, g, RankinSelbergTheory.rv, dotProduct]
    simp only [hd]
    let y : AdelicRowVector K (Fin 1) := fun _ => t
    let : AddAction (Fin 1 → K) (AdelicRowVector K (Fin 1)) := RankinSelbergTheory.ra
    have h := (RankinSelbergTheory.fdT (RankinSelbergTheory.μV K (Fin 1)) (.refl _) (measurable_add_const y) fun _ _ => add_assoc _ _ _)
    have : MeasurableConstVAdd (Fin 1 → K) (AdelicRowVector K (Fin 1)) := ⟨fun ξ => measurable_const_add (RankinSelbergTheory.rv ξ)⟩
    have : VAddInvariantMeasure (Fin 1 → K) (AdelicRowVector K (Fin 1)) (RankinSelbergTheory.μV K (Fin 1)) :=
      ⟨fun ξ s _ => measure_preimage_add _ (RankinSelbergTheory.rv ξ) s⟩
    have per : ∀ (η : Fin 1 → K) (u : AdelicRowVector K (Fin 1)), g 0 ((RankinSelbergTheory.rv η + u) 0) = g 0 (u 0) := fun η u => by
      simp [g, RankinSelbergTheory.rv, mul_add, AddChar.map_add_eq_mul, hr, ← map_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat]
    have h2 := h.setIntegral_eq RankinSelbergTheory.fdV (f := fun u => g 0 ((u + y) 0)) fun η u => by
      show g 0 ((RankinSelbergTheory.rv η + u + y) 0) = _
      rw [add_assoc, per]
    rw [(measurePreserving_add_right (RankinSelbergTheory.μV K (Fin 1)) y).setIntegral_preimage_emb (measurableEmbedding_addRight y)
      fun u => g 0 (u 0)] at h2
    have gm : ∀ u : AdelicRowVector K (Fin 1), g 0 ((u + y) 0) = g 0 (u 0) * g 0 t := fun u => by
      simp [g, y, mul_add, AddChar.map_add_eq_mul]; ring
    simp only [gm, integral_mul_const] at h2
    exact by_contra fun z => c (mul_left_cancel₀ z (h2.symm.trans (mul_one _).symm))
  have ev : ∀ x, χ x = χK K (φK K (-ξ 0) * x) := fun x => by
    rw [map_neg, neg_mul, AddChar.map_neg_eq_inv]
    exact eq_inv_of_mul_eq_one_left (hg x)
  refine ⟨-ξ 0, fun e => ?_, ev⟩
  obtain ⟨x, hx⟩ := hnt
  exact hx (by rw [ev x, e, map_zero, zero_mul, AddChar.map_zero_eq_one])

variable {Kp : Type} [Field Kp] [NumberField Kp] {m : ℕ}

end ArtinGaloisProofs.AdelicPoissonSummation
