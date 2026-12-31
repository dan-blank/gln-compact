import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements

open Pointwise RingTheory.Sequence

namespace AbsoluteGrothendieck

theorem mem_of_reg {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r s : R) (h : IsSMulRegular (QuotSMulTop r M) s) (x : M)
    (hx : s • x ∈ r • (⊤ : Submodule R M)) : x ∈ r • (⊤ : Submodule R M) :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ s).mp h x hx

theorem ring_reg {R : Type} [CommRing R] [IsDomain R] (f₁ f₂ : R) (hf₁ : f₁ ≠ 0)
    (hdiv : ∀ a : R, f₁ ∣ f₂ * a → f₁ ∣ a) : IsWeaklyRegular R [f₁, f₂] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨fun x y h => mul_left_cancel₀ hf₁ h, ?_⟩
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ f₂).mpr ?_
  intro a ha
  obtain ⟨b, -, hb⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  obtain ⟨c, hc⟩ := hdiv a ⟨b, by rw [← smul_eq_mul f₂, ← hb, smul_eq_mul]⟩
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨c, Submodule.mem_top, by rw [hc, smul_eq_mul]⟩

end AbsoluteGrothendieck
