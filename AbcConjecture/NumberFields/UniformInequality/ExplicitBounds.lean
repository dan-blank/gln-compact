module
public import AbcConjecture.NumberFields.UniformInequality.RelationBounds

@[expose] public section

namespace AbcNumberFields
open UniformInequality

def kOf (s : ℕ) (mf kf : ℕ → ℕ) (d t : ℕ) : ℕ := kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))
def CalcWith (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → Calc ι κ φ n s k (B k) (B k)
def CertificateWith (s : ℕ) (mf kf : ℕ → ℕ) : Prop := ∀ l, HasCertificateAt s l (mf l) (kf l)

end AbcNumberFields
