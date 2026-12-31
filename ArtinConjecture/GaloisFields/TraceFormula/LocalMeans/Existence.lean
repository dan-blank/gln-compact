import ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.Statement
import ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_norm7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation

section gen
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def LocValD (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ)
    (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, ∃ φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ, (∀ c, Continuous (φ c)) ∧
    ∀ c t m, (∀ h, IsSplitLocalMean T g n r M v (Ds i μ) h c t m ↔ m = φ c t) ∧
      ∀ h, IsInertLocalMean T g n r M v (Ds i μ) h c t m ↔ m = φ c t

def LocalMeanFactorisationData (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ)
    (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n) : Prop :=
  ∃ (Ap : (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (e : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → (places k).V → ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ),
    (∀ v c t, Ap v c t ≠ 0) ∧ (∀ v c, Continuous (Ap v c)) ∧
    ∀ i μ, IsSupportedOffS T Tw n gc μ → (∀ v c t, MvC T g n r M v (Ds i μ) c t = Ap v c t * e i μ v c t) ∧
      ∀ c, (∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc → ∃ B : ℝ, ∀ P : Finset (places k).V, ∀ t ∈ Kc,
          ‖∏ v ∈ P, e i μ v c t‖ ≤ B) ∧
        ∀ Kc : Set (Fin c.1 → ℝ), IsCompact Kc →
          TendstoUniformlyOn (fun (P : Finset (places k).V) t => ∏ v ∈ P, e i μ v c t) (E7 T Tw n gc R M i μ c)
            Filter.atTop Kc

theorem normA_ofD (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (Tw : Tower2 k) (M : ℝ) (r : ℕ)
    (Ds : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → FiniteLocalData g n)
    (h1 : LocValD T gc g n Tw M r Ds) (h2 : LocalMeanFactorisationData T gc g R n Tw M r Ds) :
    LocalMeanProductLimit₂ (T := T) (gc := gc) (g := g) (R := R) (n := n) (Tw := Tw) (M := M) (r := r) (MvC T g n r M) Ds := by
  have hMc : ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ v, HasLocalMean T g n r M v (Ds i μ) ∧
      ∀ c, Continuous (MvC T g n r M v (Ds i μ) c) := by
    intro i μ hμ v
    obtain ⟨φ, hφc, hφ⟩ := h1 i μ hμ v
    refine ⟨hasLocalMean_of_iff T g n r M v _ φ hφ, fun c => ?_⟩
    have : MvC T g n r M v (Ds i μ) c = φ c := funext (localMean_eq_of_iff T g n r M v _ φ hφ c)
    rw [this]; exact hφc c
  refine ⟨hMc, ?_⟩
  obtain ⟨Ap, e, hAp0, hApc, hF⟩ := h2
  refine ⟨fun P c t => ∏ v ∈ P, Ap v c t, fun P c t => Finset.prod_ne_zero_iff.mpr fun v _ => hAp0 v c t,
    fun P c => continuous_finsetProd _ fun v _ => hApc v c, ?_⟩
  intro i μ hμ c
  obtain ⟨hfac, hc⟩ := hF i μ hμ
  obtain ⟨hB, hU⟩ := hc c
  have key : ∀ (P : Finset (places k).V) t, (∏ v ∈ P, MvC T g n r M v (Ds i μ) c t) / (∏ v ∈ P, Ap v c t) =
      ∏ v ∈ P, e i μ v c t := by
    intro P t
    simp_rw [hfac _ c t]
    rw [Finset.prod_mul_distrib, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun v _ => hAp0 v c t)]
  have hGc : ∀ P : Finset (places k).V, Continuous fun t => ∏ v ∈ P, e i μ v c t := by
    intro P
    have : (fun t => ∏ v ∈ P, e i μ v c t) =
        fun t => (∏ v ∈ P, MvC T g n r M v (Ds i μ) c t) / (∏ v ∈ P, Ap v c t) := funext fun t => (key P t).symm
    rw [this]
    exact (continuous_finsetProd _ fun v _ => (hMc i μ hμ v).2 c).div (continuous_finsetProd _ fun v _ => hApc v c)
      fun t => Finset.prod_ne_zero_iff.mpr fun v _ => hAp0 v c t
  refine ⟨fun Kc hK => ?_, fun Λ F hF hFc => ?_⟩
  · obtain ⟨B, hB⟩ := hB Kc hK
    exact ⟨B, fun P t ht => by rw [key]; exact hB P t ht⟩
  · simp_rw [key]
    have := (Λ.fin _ c.2.1).1
    exact tend_int (Λ.ν c.2.1) (Λ.d c.2.1) ((Λ.fin _ c.2.1).2.1) ((Λ.fin _ c.2.1).2.2) F hF hFc
      (fun P t => ∏ v ∈ P, e i μ v c t) (E7 T Tw n gc R M i μ c) hGc (hU _ hFc)
end gen

end ArtinGaloisProofs.a12_l7n_norm7
