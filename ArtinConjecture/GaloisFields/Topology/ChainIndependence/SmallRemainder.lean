import ArtinConjecture.GaloisFields.Topology.ChainIndependence.ShortVerticesNonSpanning
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z4ind5
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble ArtinGaloisProofs.IntegralChainIndependence

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {A : Type} [AddCommGroup A]
  {θ : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A} (hinv : ∀ γ t a, ∀ v ∈ X.U, θ (t.map (γ * ·)) (iK K N γ * a * v) = θ t a)
  (hns : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → θ t = 0) (hcob : ArtinSoluble.Z.K.cob θ = 0)

include hinv hns hcob in
theorem chain_eq4 (hH : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint) (hS : X.Std) {c : ℝ} (hc : c < 1 / (2 * N)) {L : X.Z → GL (Fin N) K}
    (hL : IsLabelling₂ X L) {n : ℕ}
    (ch ch' : (Fin n → X.Z) →₀ ℤ) (P : (Fin (n + 1) → X.Z) →₀ ℤ) (R : (Fin n → X.Z) →₀ ℤ)
    (hP : ∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2)
    (hR : ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.FactorFourRemainder.Small4 X σ ∧
      ∀ i, X.Short c (σ i))
    (hid : ∀ f : (Fin n → X.Z) → ℂ, (∀ g σ, f (ArtinGalois.SmallTriangulationOrientation.tr X g σ) = f σ) →
      ∑ σ ∈ ch.support, (ch σ : ℂ) * f σ = ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ +
        ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i)) +
        ∑ σ ∈ R.support, (R σ : ℂ) * f σ) :
    ev (lval X θ L) ch = ev (lval X θ L) ch' := by
  have hR0 : ev (lval X θ L) R = 0 := by
    show Finsupp.linearCombination ℤ (lval X θ L) R = 0
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hR σ hσ
    have hl := hns _ (not_spans_labels_of_short_of_small_four X hH hS hc hL σ ⟨h1, h2⟩ h3 h4)
    simp [lval, hl]
  have key := chain_eq hinv hns hcob hH hS hL ch (ch' + R) P 0 hP (by simp) (fun f hf => by
    have hadd : ∑ σ ∈ (ch' + R).support, ((ch' + R) σ : ℂ) * f σ =
        ∑ σ ∈ ch'.support, (ch' σ : ℂ) * f σ + ∑ σ ∈ R.support, (R σ : ℂ) * f σ :=
      Finsupp.sum_add_index' (h := fun σ (a : ℤ) => (a : ℂ) * f σ) (by simp) (by intros; simp [add_mul])
    rw [hid f hf, hadd]
    simp only [Finsupp.support_zero, Finset.sum_empty, add_zero]
    ring)
  rw [key, map_add, hR0, add_zero]

end ArtinGaloisProofs.z4ind5
