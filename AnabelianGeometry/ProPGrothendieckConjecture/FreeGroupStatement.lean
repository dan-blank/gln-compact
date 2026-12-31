import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def IsFreeProPOn₃ {r : ℕ} (a : Fin r → Q) : Prop := 2 ≤ r ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : Fin r → P,
  ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α
def ActsOnExteriorPowerBy (O : Subgroup Q) (n : ℕ) (c : Q → Q) (u : ℤ_[p]) : Prop := ∃ h : ∀ x ∈ O, c x ∈ O,
  ∀ (l : Fin n → O →* Multiplicative ℤ_[p]) (x : Fin n → O), (∀ i, Continuous (l i)) →
    (Matrix.of fun i k => (l i ⟨c (x k), h _ (x k).2⟩).toAdd).det = u * (Matrix.of fun i k => (l i (x k)).toAdd).det
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] (r : ℕ) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E)
end
end ProPGrothendieck
