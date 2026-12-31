import Mathlib
set_option autoImplicit false
open MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.AdicCompleteApproximation

theorem isAdicComplete_of_finite (R M : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsAdicComplete (IsLocalRing.maximalIdeal R) M := by
  rw [← AdicCompletion.of_bijective_iff]
  refine ⟨AdicCompletion.of_injective_iff.mpr inferInstance, fun y => ?_⟩
  obtain ⟨t, rfl⟩ :=
    AdicCompletion.ofTensorProduct_surjective_of_finite (IsLocalRing.maximalIdeal R) M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r m =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (IsLocalRing.maximalIdeal R) R r
    refine ⟨a • m, ?_⟩
    have e : AdicCompletion.of (IsLocalRing.maximalIdeal R) R a =
        algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) a := by
      rw [AdicCompletion.algebraMap_apply]; rfl
    rw [AdicCompletion.ofTensorProduct_tmul, e, algebraMap_smul, map_smul]
  | add s t hs ht =>
    obtain ⟨u, hu⟩ := hs
    obtain ⟨v, hv⟩ := ht
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩

variable {ι A : Type} [Finite ι] [CommRing A]

end ArtinGaloisProofs.AdicCompleteApproximation
