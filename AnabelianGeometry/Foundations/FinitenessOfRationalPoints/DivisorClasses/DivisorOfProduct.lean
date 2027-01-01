import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem CutNOPushA_push (s : ConstantPreservingAut₃ K F) {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) :
    IsDivOf K F (s.σ f) (HDiv.push s D) := fun W t ht => by
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

end B
end PadicSections
