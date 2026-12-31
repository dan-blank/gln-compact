import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.ZeroDivisorConstant
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ValuesAtPlace

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

open Classical in
noncomputable def PlaceValue (V : HPlace k F) (h : F) : k :=
  if hh : ∃ c : k, V.1.valuation (h - algebraMap k F c) < 1 then hh.choose else 0

theorem placeValue_eq {V : HPlace k F} {h : F} {c : k} (hc : V.1.valuation (h - algebraMap k F c) < 1) :
    PlaceValue V h = c := by
  have hh : ∃ c : k, V.1.valuation (h - algebraMap k F c) < 1 := ⟨c, hc⟩
  unfold PlaceValue
  rw [dif_pos hh]
  exact PadicSections.K.PlaceFunctionValue.uniq hh.choose_spec hc

theorem fontaineMazurCompatibleSystem₂_value [IsAlgClosed k] (hF : IsFunField k F) {V : HPlace k F} {h : F} (hm : h ∈ V.1) :
    V.1.valuation (h - algebraMap k F (PlaceValue V h)) < 1 := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_value_thm (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) (g := h) hm
  rw [placeValue_eq hc]; exact hc

theorem fontaineMazurCompatibleSystem₂_div [IsAlgClosed k] (hF : IsFunField k F) {f : F} (hf : f ≠ 0) :
    ∃ D, IsDivOf k F f D := PadicSections.K.exists_isDivOf_of_ne_zero₃ hF hf

theorem fontaineMazurCompatibleSystem₂_div_ord [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : D V = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f :=
  (PadicSections.K.ord_eq_of_isDivOf₂ hF hD V).symm

theorem fontaineMazurCompatibleSystem₂_places [IsAlgClosed k] (hF : IsFunField k F) : Infinite (HPlace k F) := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.infinite_places (k := k) (F := F)

theorem fontaineMazurCompatibleSystem₂_avoid [IsAlgClosed k] (hF : IsFunField k F) (S : Finset (HPlace k F)) :
    ∃ V, V ∉ S := by
  have := fontaineMazurCompatibleSystem₂_places hF
  exact Infinite.exists_notMem_finset S

theorem fontaineMazurCompatibleSystem₂_ne_zero [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨V, -⟩ := fontaineMazurCompatibleSystem₂_avoid hF ∅
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have h := hD V t ht
  rw [map_zero] at h
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h.symm

theorem fontaineMazurCompatibleSystem₂_mem_iff [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : f ∈ V.1 ↔ 0 ≤ D V := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  rw [fontaineMazurCompatibleSystem₂_div_ord hF hD]
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) f

theorem fontaineMazurCompatibleSystem₂_lt_iff [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : V.1.valuation f < 1 ↔ 1 ≤ D V := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  rw [fontaineMazurCompatibleSystem₂_div_ord hF hD]
  have h := AbsoluteGrothendieck.ClassGroupPTorsion.C.val_lt_one_iff (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) f
  rw [h, or_iff_right (fontaineMazurCompatibleSystem₂_ne_zero hF hD)]

end G
end PadicSections
