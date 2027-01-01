import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem comap_ne_top_of_finiteDimensional {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (W : ValuationSubring L) (hW : W ≠ ⊤) :
    W.comap (algebraMap K L) ≠ ⊤ := by
  intro h
  have hK : ∀ c : K, algebraMap K L c ∈ W := fun c => by
    have : c ∈ W.comap (algebraMap K L) := h ▸ ValuationSubring.mem_top c
    exact ValuationSubring.mem_comap.1 this
  apply hW
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
  let S : Subalgebra K L :=
    { carrier := W
      mul_mem' := fun ha hb => W.mul_mem _ _ ha hb
      one_mem' := W.one_mem
      add_mem' := fun ha hb => W.add_mem _ _ ha hb
      zero_mem' := W.zero_mem
      algebraMap_mem' := hK }
  have hint : IsIntegral K x⁻¹ := Algebra.IsIntegral.isIntegral _
  have hxa : x ∈ Algebra.adjoin K ({x⁻¹} : Set L) := by
    have h1 : x ∈ IntermediateField.adjoin K ({x⁻¹} : Set L) := by
      have := inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹)
      rwa [inv_inv] at this
    have h2 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
    rw [← h2]
    exact h1
  have hle : Algebra.adjoin K ({x⁻¹} : Set L) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hinv)
  exact hx (hle hxa)

end G
end PadicSections
