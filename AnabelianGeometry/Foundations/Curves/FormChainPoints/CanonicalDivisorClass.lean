import Mathlib
import AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionStatements
import AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.CanonicalDivisorPoints

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FamilyStatements PadicSections.G.PDivisionStatements

theorem deg_nInf {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (N : ℤ) : (C.nInf N).deg = N := by
  have e : (C.nInf N).deg = B.degHom Ω C.F (N • Finsupp.single C.inf 1) := rfl
  rw [e, map_zsmul]
  show N • B.HDiv.deg (Finsupp.single C.inf (1 : ℤ)) = N
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1 C.inf]
  simp

end PadicSections.G.CanonicalDivisorPoints
