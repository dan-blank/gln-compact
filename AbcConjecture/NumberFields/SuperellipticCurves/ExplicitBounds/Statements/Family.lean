module
public import AbcConjecture.NumberFields.Vojta.Statement
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Heights
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Fekete
public import AbcConjecture.NumberFields.Vojta.Effective.Statement

@[expose] public section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds

open MvPolynomial

def polyCount (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def gridBound (m r : ℕ) : ℕ := polyCount m r * r

noncomputable section

open NumberField Height IsDedekindDomain Real Module AbcNumberFields.CurveCount AbcNumberFields.V.EffectiveHeightInequalities

def GridWith : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, Bounded r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, gridBound (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, Bounded r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

end

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds
