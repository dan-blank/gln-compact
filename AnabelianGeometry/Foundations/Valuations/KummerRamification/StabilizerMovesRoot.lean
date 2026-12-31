import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantField.Main
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import AnabelianGeometry.Foundations.Valuations.KummerRamification.DistinctValues
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section
namespace PadicSections
namespace G
open B

section Gen
variable {K₀ M₀ : Type} [Field K₀] [Field M₀] [Algebra K₀ M₀]

theorem aRes5H5_adj (E : IntermediateField K₀ M₀) (y : M₀) :
    IntermediateField.adjoin K₀ ((E : Set M₀) ∪ {y}) ≤
      (IntermediateField.adjoin E {y}).restrictScalars K₀ := by
  rw [IntermediateField.adjoin_le_iff]
  rintro b (hb | hb)
  · exact (IntermediateField.mem_restrictScalars K₀).2
      (IntermediateField.adjoin.range_algebraMap_subset E {y} ⟨⟨b, hb⟩, rfl⟩)
  · rw [Set.mem_singleton_iff] at hb
    rw [hb]
    exact (IntermediateField.mem_restrictScalars K₀).2 (IntermediateField.mem_adjoin_simple_self E y)

theorem aRes5H5_keep (E : IntermediateField K₀ M₀) (U : ValuationSubring M₀) {l : ℕ} (hl : l.Prime)
    {y : M₀} {f : E} (hy : y ^ l = (f : M₀)) {γ : ValuationSubring.ValueGroup U} (hγ0 : γ ≠ 0)
    (hγ1 : γ < 1) (hc : ∀ c : E, c ≠ 0 → ∃ n : ℤ, U.valuation (c : M₀) = γ ^ n) {m : ℤ}
    (hm : U.valuation y ^ l = γ ^ m) (hlm : ¬ (l : ℤ) ∣ m) (σ : M₀ ≃ₐ[K₀] M₀)
    (hσ : ∀ c : E, σ (c : M₀) = c) {ζ : M₀} (hσy : σ y = ζ * y) (hζ : U.valuation ζ = 1)
    (a : M₀) (ha : a ∈ IntermediateField.adjoin K₀ ((E : Set M₀) ∪ {y})) : σ a ∈ U ↔ a ∈ U := by
  have ha' : a ∈ IntermediateField.adjoin E {y} := aRes5H5_adj E y ha
  have := aRes5H4_inv (L := E) U.valuation hl hy hγ0 hγ1 hc hm hlm σ.toRingHom hσ hσy hζ ha'
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff]
  exact this

end Gen

end G
end PadicSections
end
