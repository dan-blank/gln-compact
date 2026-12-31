import Mathlib
import AnabelianGeometry.Foundations.Curves.DoubleCovers.Fibers

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverDivisor

open PadicSections.B QuadraticCoverFibre

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y] [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

omit [IsAlgClosed k] in
theorem div_push (s : ConstantPreservingAut₃ k Y) {f : Y} {D : HDiv k Y} (hD : IsDivOf k Y f D) :
    IsDivOf k Y (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)

theorem div_uniq {L : Type} [Field L] [Algebra k L] (hL : IsFunField k L) {f : L}
    {D D' : HDiv k L} (hD : IsDivOf k L f D) (hD' : IsDivOf k L f D') : D = D' := by
  ext V
  rw [← PadicSections.K.ord_eq_of_isDivOf₂ hL hD V, ← PadicSections.K.ord_eq_of_isDivOf₂ hL hD' V]

omit [IsAlgClosed k] in
theorem div_mul {L : Type} [Field L] [Algebra k L] {f g : L} {D E : HDiv k L}
    (hD : IsDivOf k L f D) (hE : IsDivOf k L g E) :
    IsDivOf k L (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

end QuadraticCoverDivisor
end G
end PadicSections
