import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Poles

open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
variable {K : Type} [Field K] [NumberField K]

namespace Weighted
theorem sqrt_ne (v : Pl K) : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne'
theorem weighted_inj {w : ℤ} {a b : Sys K} {v} (h : weighted w a v = weighted w b v) : a v = b v :=
  Multiset.map_injective (mul_right_injective₀ (zpow_ne_zero _ (sqrt_ne v))) h
theorem norm_weighted {w : ℤ} {a : Sys K} {v} (h : ∀ z ∈ a v, ‖z‖ = 1) : ∀ z ∈ weighted w a v, ‖z‖ = √(q v) ^ w := fun z m => by
  obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m
  simp [h y my, abs_of_nonneg (Real.sqrt_nonneg _)]
end Weighted
open Weighted

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
