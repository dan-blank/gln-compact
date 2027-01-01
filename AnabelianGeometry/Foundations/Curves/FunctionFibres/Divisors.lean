import AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G

open PadicSections.B

structure FunctionFieldDivisorFacts (K F : Type) [Field K] [Field F] [Algebra K F] : Prop where
  unif : ∀ V : HPlace K F, ∃ t, IsUnif V t
  ne : Nonempty (HPlace K F)
  ex : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D
  cst : ∀ f : F, IsDivOf K F f 0 → ∃ c : K, f = algebraMap K F c

theorem functionFieldDivisorFacts_of {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (hF : IsFunField K F) : FunctionFieldDivisorFacts K F := by
  obtain ⟨-, hU, hD, hL, hinf, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  exact ⟨hU, @Infinite.nonempty _ hinf, hD, fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf⟩

end G
end PadicSections
