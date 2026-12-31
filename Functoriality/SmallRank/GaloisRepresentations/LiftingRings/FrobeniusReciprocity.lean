import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.CharacterTwistStatement
section

namespace LiftingRingComputation

open Representation

universe u

variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

theorem irr_iff (ρ : Representation C G V) : ρ.IsIrreducible ↔ (∃ v : V, v ≠ 0) ∧
    ∀ U : Submodule C V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun U hU => ?_⟩
    · by_contra hc
      push Not at hc
      refine (bot_ne_top (α := Subrepresentation ρ)) (Subrepresentation.ext ?_)
      ext v
      simp [hc v]
    · rcases eq_bot_or_eq_top (⟨U, fun g v hv => hU g v hv⟩ : Subrepresentation ρ) with h | h
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · rintro ⟨⟨v, hv⟩, h⟩
    have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h => hv (by
      have h1 : (⊥ : Submodule C V) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have : v ∈ (⊥ : Submodule C V) := by rw [h1]; trivial
      simpa using this)⟩
    refine ⟨fun U => ?_⟩
    rcases h U.toSubmodule (fun g v hv => U.apply_mem_toSubmodule g hv) with h | h
    · exact Or.inl (Subrepresentation.ext h)
    · exact Or.inr (Subrepresentation.ext h)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Module

universe u

namespace Dyadic

variable {F Ω W : Type u} [Field F] [Field Ω] [Algebra F Ω] [Group W] {m : ℕ}
  (D : Dyadic F Ω W m)

theorem val_lt (σ : Ω ≃ₐ[F] Ω) {a : Ω} (ha : D.𝒪.valuation a < 1) :
    D.𝒪.valuation (σ a) < 1 := by
  by_contra h
  rcases eq_or_ne a 0 with rfl | h0
  · simp at h
  have h1 : (σ a)⁻¹ ∈ D.𝒪 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 h)
  have h2 := D.stable σ.symm _ h1
  rw [map_inv₀, AlgEquiv.symm_apply_apply, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at h2
  exact absurd ha (not_lt.2 h2)

theorem pm {σ : Ω ≃ₐ[F] Ω} (h : σ ∈ D.K.fixingSubgroup) : σ D.α = D.α ∨ σ D.α = -D.α := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, D.sq, map_add, map_one, map_mul, AlgEquiv.commutes,
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ D.xK]

variable [CharZero F] [IsGalois F Ω]

end Dyadic

end LiftingRingComputation
end
