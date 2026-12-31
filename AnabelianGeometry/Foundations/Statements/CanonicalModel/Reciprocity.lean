import Mathlib
import AnabelianGeometry.Foundations.FuchsianUniformization.Statement
noncomputable section
open UpperHalfPlane NumberField IsDedekindDomain
open scoped MatrixGroups
namespace PadicSections.Fuchs
abbrev FiniteAdelesOf₂ (L : Type) [Field L] [NumberField L] : Type := FiniteAdeleRing (𝓞 L) L
abbrev FiniteAdelicQuaternionAlgebra {L : Type} [Field L] [NumberField L] (a b : L) : Type := QuaternionAlgebra (FiniteAdelesOf₂ L) (algebraMap L _ a) 0 (algebraMap L _ b)
abbrev Qb : Type := algebraicClosure ℚ ℂ
section D
variable {L M : Type} [Field L] [NumberField L] [Field M] [Algebra ℂ M] {a b : L}
def co (y : FiniteAdelicQuaternionAlgebra a b) : Fin 4 → FiniteAdelesOf₂ L := ![y.re, y.imI, y.imJ, y.imK]
def IsIntegralQuaternion (y : FiniteAdelicQuaternionAlgebra a b) : Prop := ∀ i v, co y i v ∈ v.adicCompletionIntegers L
def IsQuaternionUnitOneModLevel (N : ℕ) (y : (FiniteAdelicQuaternionAlgebra a b)ˣ) : Prop := ∃ z z', IsIntegralQuaternion z ∧ IsIntegralQuaternion z' ∧ y.1 = 1 + N • z ∧ (y⁻¹).1 = 1 + N • z'
def mr (τ : L →+* ℝ) (b : L) (s : ℝ) (x : Fin 4 → L) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ (x 0) + τ (x 1) * s, τ b * (τ (x 2) + τ (x 3) * s); τ (x 2) - τ (x 3) * s, τ (x 0) - τ (x 1) * s]
def IsRationalImage (τ : L →+* ℝ) (s : ℝ) (x : Fin 4 → L) (γ : (FiniteAdelicQuaternionAlgebra a b)ˣ) (g : SL(2, ℝ)) : Prop :=
  (∀ i, co γ.1 i = algebraMap L _ (x i)) ∧ ∃ c : ℝ, g.1 = c • mr τ b s x
def IsTowerMeromorphicFunction (X : MeromorphicFunctionField₂ M) (τ : L →+* ℝ) (s : ℝ) (φ : (FiniteAdelicQuaternionAlgebra a b)ˣ → M) : Prop :=
  (∀ x γ g y, IsRationalImage τ s x γ g → φ (γ * y) = X.act g (φ y)) ∧ (∀ y z, (∃ r, z.1 = algebraMap (FiniteAdelesOf₂ L) _ r) → φ (y * z) = φ y) ∧
    ∃ N ≠ 0, ∀ y u, IsQuaternionUnitOneModLevel N u → φ (y * u) = φ y
end D
end PadicSections.Fuchs
