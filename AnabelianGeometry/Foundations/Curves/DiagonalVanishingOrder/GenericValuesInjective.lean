import Mathlib
import AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericRegularity
import AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem eq_zero_of_valuation_algebraMap_lt_one₃ (C : Cv K Ω) (V : C.CurvePlace₂) {c : Ω} (h : V.1.valuation (algebraMap Ω C.F c) < 1) :
    c = 0 := by
  by_contra hc
  rw [Cv.curve_valuation_algebraMap_eq_one V hc] at h
  exact lt_irrefl _ h

theorem value_algebraMap₂ (C : Cv K Ω) (V : C.CurvePlace₂) (c : Ω) : C.vl V (algebraMap Ω C.F c) = c :=
  Cv.placeValue_eq_of_valuation_sub_lt_one (by simp)

theorem valuation_sub_value_lt_one_of_uniformizer (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨t, ht⟩ := hun V
  exact Cv.valuation_sub_placeValue_lt_one₅ hcj ht hf

theorem value_add_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f g : C.F} (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f + g) = C.vl V f + C.vl V g := by
  apply Cv.placeValue_eq_of_valuation_sub_lt_one
  have e : f + g - algebraMap Ω C.F (C.vl V f + C.vl V g) =
      (f - algebraMap Ω C.F (C.vl V f)) + (g - algebraMap Ω C.F (C.vl V g)) := by
    rw [map_add]; ring
  rw [e]
  exact Valuation.map_add_lt _ (valuation_sub_value_lt_one_of_uniformizer C hcj hun V hf) (valuation_sub_value_lt_one_of_uniformizer C hcj hun V hg)

theorem value_neg_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) : C.vl V (-f) = -C.vl V f := by
  apply Cv.placeValue_eq_of_valuation_sub_lt_one
  have e : -f - algebraMap Ω C.F (-C.vl V f) = -(f - algebraMap Ω C.F (C.vl V f)) := by
    rw [map_neg]; ring
  rw [e, Valuation.map_neg]
  exact valuation_sub_value_lt_one_of_uniformizer C hcj hun V hf

theorem value_mul_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f g : C.F} (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f * g) = C.vl V f * C.vl V g := by
  obtain ⟨t, ht⟩ := hun V
  exact Cv.placeValue_mul hcj ht hf hg

theorem eq_of_value_eq_at_generic_point (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) {a b : C.F} (ha : a ∈ C.FunctionSubfieldOver L) (hb : b ∈ C.FunctionSubfieldOver L)
    (h : C.vl P a = C.vl P b) : a = b := by
  have haP := mem_place_of_genericPoint C L P hP a ha
  have hbP := mem_place_of_genericPoint C L P hP b hb
  have hd : a - b ∈ C.FunctionSubfieldOver L := sub_mem ha hb
  have hdP : a - b ∈ P.1 := sub_mem haP hbP
  have h0 : C.vl P (a - b) = 0 := by
    rw [sub_eq_add_neg, value_add_of_mem C hcj hun P haP (neg_mem hbP), value_neg_of_mem C hcj hun P hbP, h,
      add_neg_cancel]
  have hs := valuation_sub_value_lt_one_of_uniformizer C hcj hun P hdP
  rw [h0] at hs
  by_cases hc : a - b ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, -, hc⟩ := hc
    rw [← hc, map_zero, sub_zero] at hs
    have := eq_zero_of_valuation_algebraMap_lt_one₃ C P hs
    rw [this, map_zero] at hc
    exact sub_eq_zero.1 hc.symm
  · exact absurd ⟨hdP, 0, L.zero_mem, hs⟩ (hP _ hd hc)

end

end PadicSections.G
