module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
public import AbcConjecture.Foundations.Places

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.CarryModel
open JetTheory

section Unif
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem H_le_log [AddCommGroup Γ] {Z : NameSampleSpace → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := exists_indep Γ h
  have hS : Unif fun ω => E ω + Z ω := (hi.shear hE fun z => Equiv.addRight z).1
  have h₁ : H (pair E Z) ≤ H (pair E fun ω => E ω + Z ω) := H_mono (hE.1.pair hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := H_pair_le hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end Unif

end AbcFoundations.Heights.CarryModel
