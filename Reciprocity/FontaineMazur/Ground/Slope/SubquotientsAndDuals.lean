import Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps
import Reciprocity.FontaineMazur.Ground.Subquotient.Subquotient
import Reciprocity.FontaineMazur.Ground.Subquotient.Dual

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F : Bundle Λ} {S' S : E.Sub}

namespace Subquotient

variable (e : Subquotient E F) (h : FinLE S' S) (t : ℝ)

include h

theorem finLE_sub : FinLE (e.sub S') (e.sub S) :=
  ⟨OrderHomClass.mono e.sub h.1, e.finDeg_sub.2 h.2, e.finDeg_sub.2 h.3⟩

theorem harderNarasimhanStep_sub : harderNarasimhanStep Sub.deg (e.sub S') (e.sub S) (t + e.shift) = e.sub (harderNarasimhanStep Sub.deg S' S t) := by
  refine le_antisymm (sSup_le fun X ⟨le, ge⟩ => ?_)
    ((e.slopesGE_iff.1 (slopesGE_harderNarasimhanStep _ h t)).le_harderNarasimhanStep (OrderHomClass.mono e.sub harderNarasimhanStep_le))
  obtain ⟨X, rfl⟩ : ∃ Y, e.sub Y = X := ⟨e.res X, by
    rw [e.sub_res, inf_of_le_left (le.trans (OrderHomClass.mono e.sub le_top)),
      sup_of_le_left ((OrderHomClass.mono e.sub bot_le).trans ge.1)]⟩
  exact OrderHomClass.mono e.sub ((e.slopesGE_iff.2 ge).le_harderNarasimhanStep (e.sub_le_sub.1 le))

theorem slopeExcess_sub :
    slopeExcess Sub.deg (e.sub S') (e.sub S) (t + e.shift) = e.ratio * slopeExcess Sub.deg S' S t := by
  rw [slopeExcess_eq_harderNarasimhanStep _ (e.finLE_sub h), e.harderNarasimhanStep_sub h, slopeExcess_eq_harderNarasimhanStep _ h,
    e.deg_sub finDeg_harderNarasimhanStep, e.deg_sub h.2, e.val_sub (harderNarasimhanStep ..), e.val_sub S']
  ring

end Subquotient

end FontaineMazurTheory
