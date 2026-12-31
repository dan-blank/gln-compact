import AnabelianGeometry.Foundations.Curves.WeilDifferentials.TailVanishing

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem valuation_sub_vl_lt_one (hF : B.IsFunField k L) (y : B.HPlace k L) (t : L) (ht : t ∈ y.1) :
    y.1.valuation (t - algebraMap k L (vl y t)) < 1 :=
  Classical.epsilon_spec (PadicSections.V.CPDeg1_value hF y ht)

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
