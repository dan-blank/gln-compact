import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.TableBaseChange
import AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.NumberFieldRestriction

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem tableRing_fractionRing_finrank (h5 : MulTableNormalityLemma.{u}) {K : Type u} [Field K] [IsAlgClosed K] {m : ℕ}
    {d : Fin (m + 1) → ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (hdeg : MulTableDegreeCondition m d c) (hdom : IsDomain (MulTableRing K m c))
    (hnorm : IsIntegrallyClosed (MulTableRing K m c)) (hfree : LinearIndependent K (MulTableMonomial K m c)) :
    IsFunField K (FractionRing (MulTableRing K m c)) ∧ IsGenus K (FractionRing (MulTableRing K m c)) (PoleOrderGapCount d) ∧
      Transcendental K (MulTableGenericPoint K m c none) ∧
      Module.finrank (IntermediateField.adjoin K ({MulTableGenericPoint K m c none} : Set _))
        (FractionRing (MulTableRing K m c)) = m + 1 := by
  have := hdom
  exact h5 K m d c hdeg hnorm _ _ _ (frac_rel c) (frac_indep hfree) (frac_gen c)

end V
end PadicSections
