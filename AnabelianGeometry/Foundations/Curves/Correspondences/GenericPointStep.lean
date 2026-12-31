import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.GenericPointStep

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem degHom_point_divisor_eq_one {p : ℕ} (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hMd : C.IsCurveModelWithThetaCharacteristic) (V : C.CurvePlace₂) :
    B.degHom Ω C.F (C.pnt V) = 1 := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  show B.HDiv.deg (Finsupp.single V 1) = 1
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  have h1 := (PadicSections.V.CBaseT_base Ω C.F hMd.1.1).2.2.2.2.2.1 V
  simp [h1]

theorem pnt_sub_pnt_mem_Div0 {p : ℕ} (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hMd : C.IsCurveModelWithThetaCharacteristic) (V W : C.CurvePlace₂) :
    C.pnt V - C.pnt W ∈ B.DegreeZeroDivisors Ω C.F := by
  show B.degHom Ω C.F (C.pnt V - C.pnt W) = 0
  rw [map_sub, degHom_point_divisor_eq_one hU hMd, degHom_point_divisor_eq_one hU hMd, sub_self]

end PadicSections.G.GenericPointStep
