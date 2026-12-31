import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaGeneratedAtPoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.DecompositionAtInfinity
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.CanonicalGenerator

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section

theorem canonical_generator_generates_inertia : Pui_Cut := inertia_generated_at_finite_point

theorem ge_gen : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (M : ℕ+) (ζ : Ω),
    IsPlaceOverPoint K O a → IsPrimitiveRoot ζ (M : ℕ) → ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ r : Ω, r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ * r := exists_inertia_root_X_sub_eq_mul

theorem canonical_generator_generates_inertia_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω)
    (ν : Ω ≃ₐ[RatFunc K] Ω) (ζ : ℕ+ → Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) → Ine K O ν →
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) →
    (∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → ν r = ζ M * r) →
    ∀ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ↔ γ ∈ ClosedCyclicSubgroup₂ ν := inertia_iff_mem_closedCyclic_at_infinity

theorem ge_can : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (a : Ω) (ζ : ℕ+ → Ω),
    IsPlaceOverPoint K O a → (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    ∃ ν : Ω ≃ₐ[RatFunc K] Ω, Ine K O ν ∧
      ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r := exists_inertia_compatible_roots_X_sub

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
