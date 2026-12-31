import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models

noncomputable section

namespace PadicSections
namespace G
namespace ModelPlaceTransport

open B UltralimitFunctionField

theorem kEq {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (σ : E ≃+* E') (h : Set.range (fun c : K => σ (algebraMap K E c)) = Set.range (algebraMap K E')) :
    ∃ τ : K ≃+* K, ∀ c, σ (algebraMap K E c) = algebraMap K E' (τ c) := by
  classical
  have h1 : ∀ c, ∃ d, σ (algebraMap K E c) = algebraMap K E' d := fun c => by
    have : σ (algebraMap K E c) ∈ Set.range (algebraMap K E') := h ▸ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := this; exact ⟨d, hd.symm⟩
  choose f hf using h1
  have inj' := (algebraMap K E').injective
  let fr : K →+* K :=
    { toFun := f
      map_one' := inj' (by rw [← hf, map_one, map_one, map_one])
      map_mul' := fun a b => inj' (by rw [← hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj' (by rw [← hf, map_zero, map_zero, map_zero])
      map_add' := fun a b => inj' (by rw [← hf, map_add, map_add, map_add, hf, hf]) }
  have bij : Function.Bijective fr := by
    refine ⟨fun a b hab => ?_, fun d => ?_⟩
    · apply (algebraMap K E).injective
      apply σ.injective
      rw [hf, hf]; exact congrArg _ hab
    · have : algebraMap K E' d ∈ Set.range (fun c : K => σ (algebraMap K E c)) := h ▸ ⟨d, rfl⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, inj' ((hf c).symm.trans hc)⟩
  exact ⟨RingEquiv.ofBijective fr bij, fun c => hf c⟩

variable {k1 KK L1 Sf k1' KK' L1' Sf' : Type} [Field k1] [Field KK] [Field L1] [Field Sf]
  [Algebra k1 L1] [Algebra KK Sf] [Algebra L1 Sf]
  [Field k1'] [Field KK'] [Field L1'] [Field Sf'] [Algebra k1' L1'] [Algebra KK' Sf'] [Algebra L1' Sf']

end ModelPlaceTransport
end G
end PadicSections
