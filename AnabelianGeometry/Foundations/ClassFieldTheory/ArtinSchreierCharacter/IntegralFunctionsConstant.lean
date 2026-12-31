import AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceStatements
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem asCst_holds : EverywhereIntegralIsConstant := by
  intro ka K _ _ _ _ hK h hh
  obtain ⟨-, -, -, hr1, -⟩ := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hL : ∀ f : K, (∀ x : B.HPlace ka K, f ∈ x.1) → f ∈ B.LSp (0 : B.HDiv ka K) := by
    intro f hf
    apply Submodule.subset_span
    intro V t _
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    exact (V.1.valuation_le_one_iff f).2 (hf V)
  have h1 := hL 1 (fun x => x.1.one_mem)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : B.LSp (0 : B.HDiv ka K))
    (by intro h0; exact one_ne_zero (congrArg Subtype.val h0))).1 hr1 ⟨h, hL h hh⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Algebra.smul_def] using this

theorem zpow_lt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (hγ : γ < 1) {k : ℤ}
    (hk : 0 < k) : γ ^ k < 1 := by
  lift k to ℕ using le_of_lt hk
  rw [zpow_natCast]
  exact pow_lt_one₀ zero_le hγ (by omega)

theorem valuation_eq_one_of_valuation_sub_one_lt_one {V : B.HPlace ka K} {z : K} (hz : V.1.valuation (z - 1) < 1) :
    V.1.valuation z = 1 := by
  have : z = 1 + (z - 1) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hz), map_one]

theorem valuation_lt_one_iff_inv_not_mem₁₀ (V : ValuationSubring K) {z : K} (hz : z ≠ 0) :
    V.valuation z < 1 ↔ z⁻¹ ∉ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀]
  constructor
  · intro h; exact ⟨(Valuation.pos_iff _).2 hz, h⟩
  · intro h; exact h.2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
