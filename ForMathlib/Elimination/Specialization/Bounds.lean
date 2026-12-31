import ForMathlib.Elimination.Ideal.Cramer
import ForMathlib.Elimination.Polynomial.BoundedMultiple
import ForMathlib.Elimination.Quotient
import ForMathlib.Elimination.Root.Bound
import ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
later_mathlib

open Set Polynomial Pointwise

namespace Size

variable {K K' Γ Γ' ι κ : Type*} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] [Fintype ι] {σ : GrowthScale} {s t g g' k m n N : ℕ}
  {G H : Set (K × K')}

local notation "𝒫" g:max S:max => Size.smallPolyValues g (insert X (C '' S))

local notation "ψ" => map (RingHom.snd K K')

variable (K K' Γ Γ' N) in
structure PartnerBounds where
  abs : K →*₀ Γ
  abs' : K' →*₀ Γ'
  bounds : Set (K × K')
  finite : bounds.Finite
  ne_zero : ∀ u ∈ bounds, u.2 ≠ 0
  tolerance : Γ'
  one_le : 1 ≤ tolerance
  exists_le : ∃ θ ∈ insert 1 bounds, (∀ u ∈ boundedElements abs N, abs u ≤ abs θ.1) ∧
    ∀ u ∈ boundedElements abs' N, abs' (θ.2 * u) ≤ 1

namespace PartnerBounds

variable {ℬ : PartnerBounds K K' Γ Γ' N} {a a₁ z : K} {b b₁ : K'} {u : K × K'}

local notation "v" => ℬ.abs
local notation "v'" => ℬ.abs'
local notation "V" => ℬ.bounds
local notation "E" => ℬ.tolerance

variable (ℬ g G) in
@[mk_iff respectsBounds_def]
structure RespectsBounds : Prop where
  sameRelations : SameRelations g G
  le : ∀ x ∈ boundedFractions g G, ∀ k ≤ g, ∀ u ∈ V ^ k, v x.1 ≤ v u.1 → v' x.2 ≤ E * v' u.2

local notation "φ" => eval₂ (RingHom.fst K K') z

variable {r : K} {ρ : K'} {α d : K × K'}

variable [IsAlgClosed K']

variable [IsAlgClosed K]

end PartnerBounds

end Size
