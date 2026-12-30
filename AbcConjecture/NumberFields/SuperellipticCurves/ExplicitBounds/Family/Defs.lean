module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Statements.Family

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family

open MvPolynomial NumberField AbcNumberFields.CurveCount

abbrev FreeCoord (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev DependentCoord (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev Coord (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := FreeCoord k n T ⊕ DependentCoord k n T

def baseCoord {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : Coord k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def rootCoord {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (Coord k n T) ℤ :=
  Fin.cases 0 (fun j => X (baseCoord n T j)) a

def systemEq {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    DependentCoord k n T → MvPolynomial (Coord k n T) ℤ
  | .inl b => rename (baseCoord n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + rootCoord n T p.2

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family
