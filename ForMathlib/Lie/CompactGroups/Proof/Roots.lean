import ForMathlib.Lie.CompactGroups.Proof.Basic

open NormedSpace
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {n : Type*} [Fintype n] [DecidableEq n] {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)} {𝔱 : Submodule ℝ (Matrix n n ℝ)}
  (skew : ∀ X ∈ 𝔨, Xᵀ = -X) (center : ∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0)
  (le : ∀ H ∈ 𝔱, H ∈ 𝔨) (abelian : ∀ H ∈ 𝔱, ∀ H' ∈ 𝔱, ⁅H, H'⁆ = 0)

include skew center le abelian

variable (maximal : ∀ Z ∈ 𝔨, (∀ H ∈ 𝔱, ⁅H, Z⁆ = 0) → Z ∈ 𝔱)

include maximal

end Science.CompactGroups
