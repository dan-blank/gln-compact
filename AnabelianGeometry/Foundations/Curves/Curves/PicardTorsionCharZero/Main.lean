import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.SubfieldModelStatements
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.DivisibleGroupTorsion
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.UpperBound
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.LowerBound
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.FunctionField
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.CountableClosedSubfield
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.Descent
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.ConstantExtensionInjective
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness

namespace PadicSections
namespace K

theorem picZeroTorsionCardCharZero_holds : PicZeroTorsionCardCharZero :=
  picZeroTorsionCardCharZero_of_descentToSmallField RC0Grp_main picZeroPrimeTorsionUpperBound_holds RC0Low_main isFunField_of_finite_ratFunc (RC0Inj_main isFunField_of_finite_ratFunc)
    (RC0Desc_main RC0Sub_main)

theorem picTorsionCard_of_card_finiteFieldClosure (hFb : PicZeroTorsionCardFiniteFieldClosure) : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite := by
  intro k F _ _ _ _ hs h g hg N hN hN0
  rcases hs with h0 | hf
  · exact picZeroTorsionCardCharZero_holds k F h g hg N hN hN0
  · exact hFb k F hf h g hg N hN hN0

end K
end PadicSections
