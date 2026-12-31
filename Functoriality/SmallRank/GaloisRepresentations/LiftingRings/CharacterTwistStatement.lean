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

noncomputable def detChar (ρ : Representation C G V) : G →* Cˣ :=
  (LinearMap.det.comp ρ).toHomUnits

def Ind (H : Subgroup G) (θ : H →* Cˣ) : Representation C G (coindV H.subtype (characterRep θ)) :=
  coind H.subtype (characterRep θ)

noncomputable def inducedTwistDet (H : Subgroup G) (θ : H →* Cˣ) :
    Representation C G (coindV H.subtype (characterRep θ)) := twist (Ind H θ) (detChar (Ind H θ))

def IsInvariantForm (ρ : Representation C G V) (B : LinearMap.BilinForm C V) : Prop :=
  ∀ g a b, B (ρ g a) (ρ g b) = B a b

def Distinct (I H : Subgroup G) (θ : H →* Cˣ) : Prop :=
  ∀ w : G, w ∉ H → ∃ a b : H, (a : G) ∈ I ∧ (b : G) = w * a * w⁻¹ ∧ θ a ≠ θ b

def InducedDetTwistProperties (m : ℕ) (I H : Subgroup G) (θ : H →* Cˣ) : Prop :=
  Module.finrank C (coindV H.subtype (characterRep θ)) = m ∧
  (inducedTwistDet H θ).IsIrreducible ∧
  (∃ B, IsInvariantForm (inducedTwistDet H θ) B ∧ B.IsSymm ∧ B.Nondegenerate ∧
    (∀ B', IsInvariantForm (inducedTwistDet H θ) B' → ∃ c : C, B' = c • B) ∧
    (∀ B', IsInvariantForm (Ind H θ) B' ↔ IsInvariantForm (inducedTwistDet H θ) B')) ∧
  (∀ g, LinearMap.det (inducedTwistDet H θ g) = 1) ∧
  (∀ (V : Type u) [AddCommGroup V] [Module C V] (ρ : Representation C G V) (v : V),
    Module.finrank C V = m → v ≠ 0 → (∀ h : H, ρ h v = (θ h : C) • v) →
    Nonempty (ρ.Equiv (Ind H θ))) ∧
  (∀ (V : Type u) [AddCommGroup V] [Module C V] (ρ : Representation C G V) (v : V)
    (χ : G →* Cˣ), Module.finrank C V = m → v ≠ 0 →
    (∀ h : H, (h : G) ∈ I → ρ h v = ((θ h : C) * (χ h : C)) • v) → ρ.IsIrreducible)

end Defs

def Mackey : Prop :=
  ∀ (C G : Type u) [Field C] [Group G] (m : ℕ) (I H : Subgroup G) [I.Normal] [H.Normal]
    (θ : H →* Cˣ), Odd m → H.index = m → I ≤ H → θ ^ 2 = 1 → Distinct I H θ → InducedDetTwistProperties m I H θ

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

def InducedTwistIrreducibleOrthogonal : Prop :=
  ∀ (F Ω W C : Type u) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [Group W]
    [Field C] (m : ℕ) (D : Dyadic F Ω W m), m.Prime → Odd m → (2 : C) ≠ 0 →
    ∃ θ : (D.K.fixingSubgroup.comap D.ι) →* Cˣ,
      (∀ h : D.K.fixingSubgroup.comap D.ι, (D.ι h D.α = D.α ∧ θ h = 1) ∨ (D.ι h D.α = -D.α ∧ θ h = -1)) ∧
      (D.K.fixingSubgroup.comap D.ι).index = m ∧
      Distinct (D.L.fixingSubgroup.comap D.ι) _ θ ∧
      InducedDetTwistProperties m (D.L.fixingSubgroup.comap D.ι) _ θ

end LiftingRingComputation
