import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace RiemannRochSpaceMembership

open B

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem isDivOf_functionDivisor (hL : IsFunField k L) {f : L} (hf : f ≠ 0) : IsDivOf k L f (FunctionFieldLFunctionRoots.dvF k f) := by
  have h : ∃ D : HDiv k L, IsDivOf k L f D := (PadicSections.V.CBaseT_base k L hL).2.2.1 f hf
  unfold FunctionFieldLFunctionRoots.dvF; rw [dif_pos h]; exact h.choose_spec

theorem mem_iff (hL : IsFunField k L) {E : HDiv k L} {z : HPlace k L} (hz : E z = 0) {f : L} (hf : f ≠ 0)
    (hfE : f ∈ LSp E) (i : ℤ) : f ∈ LSp (E - Finsupp.single z i) ↔ i ≤ FunctionFieldLFunctionRoots.dvF k f z := by
  have hD := isDivOf_functionDivisor hL hf
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base k L hL).2.1 z
  rw [mem_LSp_iff_inL]
  constructor
  · intro h
    have a := h z t ht
    rw [hD z t ht, Finsupp.sub_apply, Finsupp.single_eq_same, hz, zero_sub, neg_neg,
      ResidueValueDivisor.zpow_unif_le_iff ht] at a
    exact a
  · intro hi V s hs
    by_cases hV : V = z
    · obtain rfl := hV
      rw [hD V s hs, Finsupp.sub_apply, Finsupp.single_eq_same, hz, zero_sub, neg_neg,
        ResidueValueDivisor.zpow_unif_le_iff hs]
      exact hi
    · rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hV), sub_zero]
      exact mem_LSp_iff_inL.1 hfE V s hs

end RiemannRochSpaceMembership

end G
end PadicSections
