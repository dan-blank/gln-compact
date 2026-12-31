import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.FamilyOfLifts
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace InvolutionNegOnCharacters

open LiftFamilyAction

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
  {f : Om[X]} {C : KCurve Om F f} {p : ℕ}

theorem isDivOf_push (s : B.ConstantPreservingAut₃ Om F) {h : F} {D : B.HDiv Om F} (hD : B.IsDivOf Om F h D) :
    B.IsDivOf Om F (s.σ h) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (B.IsUnif.of_push s V ht)

theorem isDivOf_mul {h h' : F} {D D' : B.HDiv Om F} (hD : B.IsDivOf Om F h D)
    (hD' : B.IsDivOf Om F h' D') : B.IsDivOf Om F (h * h') (D + D') := by
  intro V t ht
  rw [map_mul, hD V t ht, hD' V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

end InvolutionNegOnCharacters
end K
end PadicSections

end
