module
public import Mathlib

@[expose] public section

namespace AbcNumberFields.V.Bertini

section Defs
variable {K : Type} [Field K] [CharZero K]

def Preserves (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def Annihilates (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def logJacobian {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def IsDual (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K) (T : ι → K) : Prop :=
  (∀ i, Annihilates κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
end Defs

def DualDerivations : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) [DecidableEq ι]
  (T : ι → K), IsTranscendenceBasis κ T → ∃ D : ι → Derivation ℚ K K, IsDual κ D T

def DerivationExt : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (L : Type) [Field L] [CharZero L]
  [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T → ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) →
  (∀ i, d (T i) = 0) → d = 0

def LogDerivIntegral : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → d q = 0 → ∀ x : K, v (d x / x) ≤ 1

def Normalisation : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T ∧ (∀ a ∈ A, IsIntegral (Algebra.adjoin κ (Set.range T)) a) ∧
    ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ

def DiscretePole : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T → ∀ ρ : K,
  ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧ (∀ b ∈ B, v b ≤ 1) ∧
    ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

def LogPlace : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) ∧ ρ ∉ O ∧
    ∀ δ, Preserves κ δ → ∃ E, Annihilates κ E ∧ ∀ x : K, (δ - E) x / x ∈ O

def LogPlaceOf : Prop := DualDerivations → LogDerivIntegral → Normalisation → DiscretePole → LogPlace

end AbcNumberFields.V.Bertini
