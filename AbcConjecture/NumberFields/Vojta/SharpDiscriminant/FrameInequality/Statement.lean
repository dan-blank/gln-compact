module
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Cartan.Statement
public import AbcConjecture.NumberFields.Vojta.LogarithmicDerivations.Statement
public import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp.End
open NumberField Module AbcVojtaHyperbolicity Filter Matrix Height

structure Violation (P : Pair) (𝒰 : Slow.Frames P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : Ambient U J F
  ι : P.K →+* 𝔸.L
  large : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    frameSum (fun β => 𝔸.val i (ι (P.logJacobian (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] Violation.field Violation.numberField

structure Tower (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  algebraic : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def RankOneDet : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

end AbcNumberFields.V.Sharp.End
