import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientProduct
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.ThetaRatioRational
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisor
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.SpecialGenerator
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Kn

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem coeff_zero_eq_placeValue (hU : IsUniversalDomain p K k Ω) (hp : p.Prime) {C : Cv K Ω} (hC : C.IsCurveModel) {V : C.CurvePlace₂} {g : C.F}
    (hg : g ∈ V.1) : C.cf V (un C V) 0 g = C.vl V g := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have ht := isUnif_chosenUniformizer C hC.1 V
  have h1 := Cv.valuation_sub_placeValue_lt_one₅ hc ht hg
  have hv : V.1.valuation g ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hg
  have h2 := LeadingCoefficientMul.lead hc ht 0 g hv
  rw [neg_zero, zpow_zero, mul_one, zero_sub, neg_neg, zpow_one] at h2
  have hlt : V.1.valuation (un C V) < 1 := ht.1
  by_contra hne
  have h3 : V.1.valuation (algebraMap Ω C.F (C.cf V (un C V) 0 g - C.vl V g)) = 1 :=
    Cv.curve_valuation_algebraMap_eq_one V (sub_ne_zero.2 hne)
  have h4 : algebraMap Ω C.F (C.cf V (un C V) 0 g - C.vl V g) =
      (g - algebraMap Ω C.F (C.vl V g)) - (g - algebraMap Ω C.F (C.cf V (un C V) 0 g)) := by
    rw [map_sub]; ring
  rw [h4] at h3
  have h5 := Valuation.map_sub V.1.valuation (g - algebraMap Ω C.F (C.vl V g))
    (g - algebraMap Ω C.F (C.cf V (un C V) 0 g))
  rw [h3] at h5
  rcases le_max_iff.1 h5 with h | h
  · exact absurd h (not_le.2 h1)
  · exact absurd (lt_of_le_of_lt h2 hlt) (not_lt.2 h)

theorem FL_le_of_le {C : Cv K Ω} {L L' : IntermediateField K Ω} (hle : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hle))

end Kn

end PadicSections.G.Mv
