import Mathlib

namespace LiftingRingComputation

open Representation

universe u

section Defs
variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

def twist (ρ : Representation C G V) (χ : G →* Cˣ) : Representation C G V where
  toFun g := (χ g : C) • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

def characterRep (θ : G →* Cˣ) : Representation C G C := twist (Representation.trivial C G C) θ

def Ind (H : Subgroup G) (θ : H →* Cˣ) : Representation C G (coindV H.subtype (characterRep θ)) :=
  coind H.subtype (characterRep θ)

end Defs

structure Dyadic (F Ω W : Type u) [Field F] [Field Ω] [Algebra F Ω] [Group W] (m : ℕ) where
  𝒪 : ValuationSubring Ω
  ϖ : F
  x : Ω
  α : Ω
  K : IntermediateField F Ω
  L : IntermediateField F Ω
  ι : W →* (Ω ≃ₐ[F] Ω)
  stable : ∀ (σ : Ω ≃ₐ[F] Ω), ∀ a ∈ 𝒪, σ a ∈ 𝒪
  two : 𝒪.valuation 2 < 1
  ϖ_ne : ϖ ≠ 0
  ϖ_lt : 𝒪.valuation (algebraMap F Ω ϖ) < 1
  unif : ∀ a ∈ L, 𝒪.valuation a < 1 → 𝒪.valuation a ≤ 𝒪.valuation (algebraMap F Ω ϖ)
  le : K ≤ L
  normalK : Normal F K
  normalL : Normal F L
  deg : Module.finrank F K = m
  xK : x ∈ K
  xO : x ∈ 𝒪
  xk : ∀ a : F, ¬ 𝒪.valuation (x - algebraMap F Ω a) < 1
  sq : α ^ 2 = 1 + algebraMap F Ω ϖ * x
  inertia : L.fixingSubgroup ≤ ι.range
  frob : ∃ w, ι w ∉ K.fixingSubgroup

end LiftingRingComputation
