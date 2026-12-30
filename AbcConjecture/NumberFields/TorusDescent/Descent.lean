module
public import AbcConjecture.NumberFields.TorusDescent.TorusLattice
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Monotonicity
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Shear
public import AbcConjecture.NumberFields.Statement.Explicit

@[expose] public section

open scoped BigOperators
noncomputable section

namespace AbcNumberFields.TorusTowers
open MvPolynomial NumberField AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def formValue {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def SeriesRoot : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 → (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def ValueRelation : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ SmallPoly X b (G i)) → Small X b P →
    ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧ SmallPoly X ((b + 2) ^ 16 ^ (r + 1)) R ∧
      ∀ (A : Type) [CommRing A] (t : Fin s → A) (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
        R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def stateTangent {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (w : Fin s → Fin r → ℚ) (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def Slopes {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) (w : Fin s → Fin r → ℚ) : Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.coords).toRingHom (formValue S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.coords).toRingHom (formValue S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.coords (pderiv c P) * formValue S i ^ k) = 0

def ArcsOrRelation : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : State X b s r a) (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → Slopes S w → (∀ i, Small 2 c (ξ i)) →
    HasRelation X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.coords ∨ HasArcs ξ a (Matrix.of (stateTangent S w))

def stepLog (d n L : ℕ) : ℕ := nextLog (symbolSize d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def ArcsOrRelationOf : Prop := SeriesRoot → ValueRelation → ArcsOrRelation
end AbcNumberFields.TorusTowers
