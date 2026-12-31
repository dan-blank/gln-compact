import Mathlib
import AnabelianGeometry.Foundations.Curves.MovingMultiples.GenericDeterminant
import AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem value_neg_of_regular {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ V.1) : C.vl V (-f) = -C.vl V f := by
  have e : -f = (-1 : Ω) • f := by rw [neg_one_smul]
  rw [e, PlaceValueLinearity.value_smul₂ C hF V _ _ hf]; ring

theorem value_inv_of_regular {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ V.1) (hf' : f⁻¹ ∈ V.1) :
    C.vl V f⁻¹ = (C.vl V f)⁻¹ := by
  by_cases h0 : f = 0
  · subst h0
    have hz : C.vl V (0 : C.F) = 0 := by simpa using PlaceValueLinearity.value_algebraMap₃ C V 0
    rw [inv_zero, hz, inv_zero]
  · have h1 : C.vl V f * C.vl V f⁻¹ = 1 := by
      rw [← PlaceValueLinearity.value_mul₃ C hF V _ _ hf hf', mul_inv_cancel₀ h0]
      simpa using PlaceValueLinearity.value_algebraMap₃ C V 1
    exact (eq_inv_of_mul_eq_one_right h1)

end PadicSections.G.Mv
