import AbcConjecture.NumberFields.Effective.Correspondence.MainStatement

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.G
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale relativeFinrank)
open AbcFoundations.WittJets.AutomorphicFormDictionary (Dat BlockActionData Par Mod Head blockOrder₂ above chi exists_mod exists_head wordSize₂)

theorem coreLarge {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

end AbcNumberFields.E.EffectiveCorrespondence
