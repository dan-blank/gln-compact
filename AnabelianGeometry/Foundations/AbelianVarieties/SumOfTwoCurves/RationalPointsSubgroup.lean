import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.ExistenceOfPoints
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem FixedPointsAddSub.a1 {G : Type} [AddCommGroup G] (a b c d : G) (h : a + -b = c + -d) :
    b + -d = a + -c := by
  have : b + -d - (a + -c) = -(a + -b - (c + -d)) := by abel
  rw [← sub_eq_zero, this, h, sub_self, neg_zero]

theorem FixedPointsAddSub.a3 {G : Type} [AddCommGroup G] (a b c d : G) (h : a + -b = c + -d) :
    a + -c = b + -d := by
  have : a + -c - (b + -d) = a + -b - (c + -d) := by abel
  rw [← sub_eq_zero, this, h, sub_self]

theorem FixedPointsAddSub.rationalPoint_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {a b : T.M} (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) : T.IsFixedOverSubfield L (a - b) :=
  fun σ hσ => by rw [smul_sub, ha σ hσ, hb σ hσ]

theorem FixedPointsAddSub.rationalPoint_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {a b : T.M} (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) : T.IsFixedOverSubfield L (a + b) :=
  fun σ hσ => by rw [smul_add, ha σ hσ, hb σ hσ]

end PadicSections.G.Mv
