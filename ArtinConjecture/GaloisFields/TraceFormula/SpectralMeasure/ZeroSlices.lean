import ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St
def UnrEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), ∃ Sg : Finset (RamanujanSelberg.Pl k), Z.Unr Sg
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem P_zero {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) : Z.P 0 = 0 := by
  funext g
  simp [Fix.P]

theorem hecke_zero {k : Fld} [NumberField k] {n : ℕ} (v : RamanujanSelberg.Pl k) (t : GL (Fin n) (v.adicCompletion k)) :
    RamanujanSelberg.hecke v t (0 : RamanujanSelberg.G k n → ℂ) = 0 := by
  funext g
  simp [RamanujanSelberg.hecke]

theorem foldr_zero {k : Fld} [NumberField k] {n : ℕ} (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin n) (v.adicCompletion k))) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (0 : RamanujanSelberg.G k n → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons, ih, hecke_zero]

theorem zeroSl_of (h : UnrEx) : ZeroSl := by
  intro k _ _ r Z hr
  obtain ⟨Sg, hSg⟩ := h k r Z
  refine ⟨Sg, hSg, ?_, ?_⟩
  · rw [P_zero]
    refine ⟨continuous_const, fun a g => rfl, fun v hv x hx g => rfl, MemLp.zero, fun e he => ⟨0, continuous_const,
      HasCompactSupport.zero, fun v hv x hx g => ⟨rfl, rfl⟩, ?_⟩⟩
    rw [P_zero, sub_zero]
    simp
  · rw [P_zero]
    refine ⟨inferInstance, measurable_const, fun x => by simp, by simp, fun l hl => ⟨integrable_zero_measure, ?_⟩⟩
    rw [integral_zero_measure, foldr_zero]
    simp [Fix.WhittakerCoefficientAt]
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
