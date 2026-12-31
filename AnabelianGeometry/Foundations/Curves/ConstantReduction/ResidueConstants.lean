import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace ConstantResidueValue

theorem placeValue_algebraMap₅ {κ F : Type} [Field κ] [Field F] [Algebra κ F] (x : B.HPlace κ F) (a : κ) :
    vl x (algebraMap κ F a) = a := by
  have hs : ∃ b : κ, x.1.valuation (algebraMap κ F a - algebraMap κ F b) < 1 := ⟨a, by simp⟩
  have h := Classical.epsilon_spec hs
  set b := vl x (algebraMap κ F a) with hb
  have h' : x.1.valuation (algebraMap κ F (a - b)) < 1 := by
    rw [map_sub]; exact h
  by_contra hne
  have h0 : a - b ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have m1 : algebraMap κ F (a - b) ∈ x.1 := x.2.1 _
  have m2 : (algebraMap κ F (a - b))⁻¹ ∈ x.1 := by rw [← map_inv₀]; exact x.2.1 _
  have hne0 : algebraMap κ F (a - b) ≠ 0 := (map_ne_zero _).2 h0
  have h1 : x.1.valuation (algebraMap κ F (a - b)) = 1 :=
    (x.1.valuation_eq_one_iff ⟨_, m1⟩).1 ⟨⟨⟨_, m1⟩, ⟨_, m2⟩, Subtype.ext (mul_inv_cancel₀ hne0), Subtype.ext (inv_mul_cancel₀ hne0)⟩, rfl⟩
  rw [h1] at h'
  exact lt_irrefl _ h'

end ConstantResidueValue
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
