import AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem vl_add₂ (hF : B.IsFunField k L) (x : B.HPlace k L) (f g : L) (hf : f ∈ x.1) (hg : g ∈ x.1) :
    vl x (f + g) = vl x f + vl x g := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF
  have e : f + g - algebraMap k L (vl x f + vl x g) =
      (f - algebraMap k L (vl x f)) + (g - algebraMap k L (vl x g)) := by rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (valuation_sub_vl_lt_one hF x f hf) (valuation_sub_vl_lt_one hF x g hg))

theorem vl_neg₂ (hF : B.IsFunField k L) (x : B.HPlace k L) (f : L) (hf : f ∈ x.1) :
    vl x (-f) = -vl x f := by
  apply vl_eq_of_isFunField_of_valuation_lt_one hF
  have e : -f - algebraMap k L (-vl x f) = -(f - algebraMap k L (vl x f)) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact valuation_sub_vl_lt_one hF x f hf

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
