import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.RationalClasses.EffectiveDivisorsFinite
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

theorem push_out_sub_out_mem_prin_of_mem_fixed {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F]
    (m : FrobeniusModel q k F) (x : PicardZero k F) (hx : x ∈ m.G) :
    HDiv.push m.pi (Quotient.out x).1 - (Quotient.out x).1 ∈ Prin k F := by
  have h1 : (QuotientAddGroup.mk (Quotient.out x) : PicardZero k F) = x := QuotientAddGroup.out_eq' x
  have h2 : m.piP (QuotientAddGroup.mk (Quotient.out x)) =
      QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds m.pi (Quotient.out x)) := rfl
  have hx' : m.piP x = x := hx
  rw [← h1, h2, pic0_mk_eq_mk_iff_sub_mem_prin₂] at hx'
  have h3 := (Prin k F).neg_mem hx'
  rw [neg_sub] at h3
  exact h3

end

end O
end PadicSections
