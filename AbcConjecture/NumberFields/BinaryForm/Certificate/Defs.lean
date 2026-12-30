module
public import AbcConjecture.NumberFields.BinaryForm.Defs
public import AbcConjecture.Preliminaries.WittJets.Defs
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

def lineMatrix {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def ClassNonzero (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ formClass p K m θ r l T s

def ElimBound (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : O K (constDepth 2 (m + 1))) (γ : ℝ),
    Q ≠ 0 → Q ∈ dEq p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      bar p _ K h ∈ DerivativeIdeal₂ p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q

def massExp (q : ℕ) : ℕ := q + 4

def massExp' (q : ℕ) : ℕ := 3 * q + 16

end AbcNumberFields.BinaryForm.Cert
