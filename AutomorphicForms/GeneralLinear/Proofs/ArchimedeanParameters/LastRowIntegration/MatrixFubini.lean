import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

abbrev StrictUpperIndexPair₂ (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def sgF : StrictUpperIndexPair₂ m ⊕ Fin m → StrictUpperIndexPair₂ (m + 1)
  | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.2 p.2⟩
  | Sum.inr j => ⟨(j.castSucc, Fin.last m), Fin.castSucc_lt_last j⟩

theorem bijective_strictUpperIndexPair_succ : Function.Bijective (sgF : StrictUpperIndexPair₂ m ⊕ Fin m → StrictUpperIndexPair₂ (m + 1)) := by
  constructor
  · rintro (⟨⟨a, b⟩, h⟩ | j) (⟨⟨a', b'⟩, h'⟩ | j') e
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq, Fin.castSucc_inj] at e
      obtain ⟨rfl, rfl⟩ := e; rfl
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq] at e
      exact absurd e.2 (Fin.castSucc_lt_last _).ne
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq] at e
      exact absurd e.2.symm (Fin.castSucc_lt_last _).ne
    · simp only [sgF, Subtype.mk.injEq, Prod.mk.injEq, Fin.castSucc_inj] at e
      rw [e.1]
  · rintro ⟨⟨a, b⟩, h⟩
    have ha : a ≠ Fin.last m := fun e => by
      subst e; exact absurd (Fin.le_last b) (not_le.2 h)
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
    by_cases hb : b = Fin.last m
    · subst hb; exact ⟨Sum.inr a', rfl⟩
    · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 hb
      exact ⟨Sum.inl ⟨(a', b'), Fin.castSucc_lt_castSucc_iff.1 h⟩, rfl⟩

def indexSuccEquiv : StrictUpperIndexPair₂ m ⊕ Fin m ≃ StrictUpperIndexPair₂ (m + 1) := Equiv.ofBijective sgF bijective_strictUpperIndexPair_succ
def glue (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) : StrictUpperIndexPair₂ (m + 1) → 𝕜 := fun p => Sum.elim u b (indexSuccEquiv.symm p)
theorem glue_s (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (s) : glue u b (sgF s) = Sum.elim u b s := by
  have : indexSuccEquiv.symm (sgF s) = s := indexSuccEquiv.symm_apply_apply s
  rw [glue, this]

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ]

theorem mp_glue : MeasurePreserving (fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => glue p.1 p.2)
    ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : StrictUpperIndexPair₂ (m + 1) => μ) indexSuccEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : StrictUpperIndexPair₂ m ⊕ Fin m => μ))
  have e : (fun p : (StrictUpperIndexPair₂ m → 𝕜) × (Fin m → 𝕜) => glue p.1 p.2) = (MeasurableEquiv.piCongrLeft (fun _ : StrictUpperIndexPair₂ (m + 1) => 𝕜) indexSuccEquiv) ∘
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : StrictUpperIndexPair₂ m ⊕ Fin m => 𝕜)).symm := by
    funext p q
    obtain ⟨s, rfl⟩ := indexSuccEquiv.surjective q
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    have : glue p.1 p.2 (indexSuccEquiv s) = Sum.elim p.1 p.2 s := glue_s _ _ s
    rw [this]
    cases s <;> rfl
  rw [e]; exact h

instance (k l : ℕ) : SigmaFinite (muM μ k l) := by unfold muM; infer_instance

end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
