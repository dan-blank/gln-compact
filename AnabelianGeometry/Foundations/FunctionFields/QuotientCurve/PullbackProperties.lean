import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.DivisorPullback

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA6

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)

theorem ram_pos (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t) (Q : HPlace K FY) :
    0 < ram hint hU' hD Q := by
  obtain ⟨t', ht'⟩ := hU Q
  exact PadicSections.H.YFixQuotA2.e_pos (P := res hint Q) rfl (isUnif_chosenBaseUniformizer hU' _) ht'
    (isDivOf_chosenDivisor₂ hD ((map_ne_zero _).2 (chosenBaseUniformizer_ne_zero hU' _)))

theorem isDivOf_algebraMap_pullback {f : F'} (hf : f ≠ 0)
    {D' : HDiv K F'} (hD' : IsDivOf K F' f D') :
    IsDivOf K FY (algebraMap F' FY f) (pb hint hU' hD D') := by
  intro Q t' ht'
  have hf' : algebraMap F' FY f ≠ 0 := (map_ne_zero _).2 hf
  have e := PadicSections.H.YFixQuotA2.ord_formula (P := res hint Q) rfl (isUnif_chosenBaseUniformizer hU' _) ht' hD'
    (isDivOf_chosenDivisor₂ hD hf') (isDivOf_chosenDivisor₂ hD ((map_ne_zero _).2 (chosenBaseUniformizer_ne_zero hU' _)))
  rw [divisorPullback_apply₃, ram, ← e]
  exact isDivOf_chosenDivisor₂ hD hf' Q t' ht'

theorem res_push (s : ConstantPreservingAut₃ K FY) (hs : ∀ c : F', s.σ (algebraMap F' FY c) = algebraMap F' FY c)
    (Q : HPlace K FY) : res hint (HPlace.push s Q) = res hint Q := by
  apply Subtype.ext
  ext x
  change s.σ.symm (algebraMap F' FY x) ∈ Q.1 ↔ algebraMap F' FY x ∈ Q.1
  have : s.σ.symm (algebraMap F' FY x) = algebraMap F' FY x := by
    rw [RingEquiv.symm_apply_eq, hs]
  rw [this]

end YFixQuotA6
end H
end PadicSections
