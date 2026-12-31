import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.UniformizerOrderOne

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

theorem isDivOf_push₅ {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F) {f : F}
    {D : HDiv K F} (hf : IsDivOf K F f D) : IsDivOf K F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

end K
end PadicSections
