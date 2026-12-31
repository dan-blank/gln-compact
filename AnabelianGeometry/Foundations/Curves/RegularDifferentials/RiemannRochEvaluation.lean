import Mathlib
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamily
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamilyData

noncomputable section

open Classical

namespace PadicSections.G.Mv.RegularEvaluationKernel

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DiagonalFunctionData

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem reg {L0 : IntermediateField K Ω} {V : C.CurvePlace₂} (hV : C.IsRationalPointOver L0 V) (hVi : V ≠ C.inf) (N : ℤ)
    {f : C.F} (hf : f ∈ LSp (C.nInf N)) : f ∈ V.1 := by
  obtain ⟨t, -, ht⟩ := hV.1
  have h := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hf) V t ht
  rw [nInf_apply_ne hVi, neg_zero, zpow_zero] at h
  exact (ValuationSubring.valuation_le_one_iff _ _).1 h

end

end PadicSections.G.Mv.RegularEvaluationKernel
