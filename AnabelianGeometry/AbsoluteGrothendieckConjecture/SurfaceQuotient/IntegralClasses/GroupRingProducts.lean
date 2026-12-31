import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.Defs

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] {V : Subgroup Φ}

theorem left_invariant_of_right_invariant_of_normal [hV : V.Normal] {f : Φ → ℤ_[p]} (hf : ∀ q : Φ, ∀ v ∈ V, f (q * v) = f q) (v : Φ)
    (hv : v ∈ V) (q : Φ) : f (v * q) = f q := by
  have h1 : q⁻¹ * v * q ∈ V := by simpa using hV.conj_mem v hv q⁻¹
  have h2 : v * q = q * (q⁻¹ * v * q) := by group
  rw [h2, hf q _ h1]

theorem lm_out_mul (f : Φ → ℤ_[p]) (hf : ∀ q : Φ, ∀ v ∈ V, f (q * v) = f q) (a : Φ) :
    f ((a : Φ ⧸ V).out) = f a := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul V a
  rw [hw, hf a w w.2]

variable [Fintype (Φ ⧸ V)]

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
