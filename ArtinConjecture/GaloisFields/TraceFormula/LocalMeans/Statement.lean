import ArtinConjecture.GaloisFields.TraceFormula.LocalMeans.RationalAgreement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section defs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def IsSplitLocalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (m : ℂ) : Prop :=
  ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x r) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) r) (σ₂ : LocalCorrespondence.Irr (g.Qs v h).x r),
      IsobaricHasFiniteParameter rr (g.Qs v h).w S (rr (g.Qs v h).x r σ₁) → IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) S (rr _ r σb) → IsConjugateTransport₂ σb σ₂ →
      ∀ (ω : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)), (g.Qs v h).Test ω (D.Φs v h) → IsUniformSplitFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * (rankinSelbergGamma (g.Qs v h).D (E.τ₁ o) σ₁ (1 / 2 + s) *
          rankinSelbergGamma (g.Qs v h).Dm (E.τ₂ o) σ₂ (1 / 2 + s)) ∂E.μ) * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-s)) =
        ha.eval (((g.Qs v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qs v h).x.q : ℂ) ^ (-(M : ℂ)))

def IsInertLocalMean (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (h : ¬ (places k).split v) (c : Cf (base T) r) (t : Fin c.1 → ℝ) (m : ℂ) : Prop :=
  ∀ S, IsPt c t S → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
      ∀ σ' : LocalCorrespondence.Irr (g.Qi v h).x r, IsobaricHasFiniteParameter rr (g.Qi v h).w S (rr (g.Qi v h).x r σ') →
      ∀ (ω : (g.Qi v h).x.Kˣ →* ℂˣ) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h)), (g.Qi v h).Test ω (D.Φi v h) → IsUniformInertFamily E →
      ∀ ha hb : Polynomial ℂ, hb ≠ 0 →
      (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma (g.Qi v h).Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
        hb.eval (((g.Qi v h).x.q : ℂ) ^ (-s)) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-s))) →
      m * hb.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ))) = ha.eval (((g.Qi v h).x.q : ℂ) ^ (-(M : ℂ)))

end defs

section proofs
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem localMean_eq_of_iff (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (hφ : ∀ c t m, (∀ h, IsSplitLocalMean T g n r M v D h c t m ↔ m = φ c t) ∧ ∀ h, IsInertLocalMean T g n r M v D h c t m ↔ m = φ c t)
    (c : Cf (base T) r) (t : Fin c.1 → ℝ) : MvC T g n r M v D c t = φ c t := by
  unfold MvC
  by_cases h : (places k).split v
  · rw [dif_pos h]
    split_ifs with hm
    · exact ((hφ c t _).1 h).mp (Classical.choose_spec hm)
    · exact absurd ⟨φ c t, ((hφ c t (φ c t)).1 h).mpr rfl⟩ hm
  · rw [dif_neg h]
    split_ifs with hm
    · exact ((hφ c t _).2 h).mp (Classical.choose_spec hm)
    · exact absurd ⟨φ c t, ((hφ c t (φ c t)).2 h).mpr rfl⟩ hm

theorem hasLocalMean_of_iff (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (g : GlobalChoices k) (n r : ℕ) (M : ℝ) (v : (places k).V) (D : FiniteLocalData g n)
    (φ : ∀ c : Cf (base T) r, (Fin c.1 → ℝ) → ℂ)
    (hφ : ∀ c t m, (∀ h, IsSplitLocalMean T g n r M v D h c t m ↔ m = φ c t) ∧ ∀ h, IsInertLocalMean T g n r M v D h c t m ↔ m = φ c t) :
    HasLocalMean T g n r M v D := fun c t =>
  ⟨fun h => ⟨φ c t, ((hφ c t (φ c t)).1 h).mpr rfl⟩, fun h => ⟨φ c t, ((hφ c t (φ c t)).2 h).mpr rfl⟩⟩

end proofs

end ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanNormalisation
