import Mathlib
import AnabelianGeometry.Foundations.Families.DefinableFunctions.BasisOrders
import AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem valuationSubringRestrict_uniq (P : HPlace k L) {f : L} {a b : k} (ha : P.1.valuation (f - algebraMap k L a) < 1)
    (hb : P.1.valuation (f - algebraMap k L b) < 1) : a = b := by
  by_contra h
  have h1 := DefinableFunctionsPart1.val_const P (sub_ne_zero.2 h)
  have e : algebraMap k L (a - b) = (f - algebraMap k L b) - (f - algebraMap k L a) := by
    rw [map_sub]; ring
  rw [e] at h1
  have := Valuation.map_sub P.1.valuation (f - algebraMap k L b) (f - algebraMap k L a)
  rw [h1] at this
  exact absurd (this.trans_lt (max_lt hb ha)) (lt_irrefl _)

theorem valuationSubringRestrict_grdVal (P : HPlace k L) {f : L} {a : k} (ha : P.1.valuation (f - algebraMap k L a) < 1) :
    grdVal P f = a := by
  have hx : ∃ c : k, P.1.valuation (f - algebraMap k L c) < 1 := ⟨a, ha⟩
  unfold grdVal
  rw [dif_pos hx]
  exact valuationSubringRestrict_uniq P hx.choose_spec ha

end HR
end G
end PadicSections
