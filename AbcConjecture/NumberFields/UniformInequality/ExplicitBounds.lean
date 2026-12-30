module
public import AbcConjecture.NumberFields.UniformInequality.Assembly

@[expose] public section

namespace AbcNumberFields
open UniformInequality

def kOf (s : ℕ) (mf kf : ℕ → ℕ) (d t : ℕ) : ℕ := kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))
def CalcWith (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → Calc ι κ φ n s k (B k) (B k)
def CertificateWith (s : ℕ) (mf kf : ℕ → ℕ) : Prop := ∀ l, HasCertificateAt s l (mf l) (kf l)

theorem Calc.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : Calc ι κ φ n s k J₀ Q) (hJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : Calc ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6
  have slow : ∀ {f : MvPolynomial ι ℤ}, Slow k Q₁ J f → Slow k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (lp_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hJ).trans h1) h2 (fun i => ⟨slow (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨slow ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6

end AbcNumberFields
