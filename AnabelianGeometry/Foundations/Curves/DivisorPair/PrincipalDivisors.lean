import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem mem_degreeZero_of_mem_principal {p : ℕ} (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {y : C.Dv}
    (hy : y ∈ B.Prin Ω C.F) : y ∈ B.DegreeZeroDivisors Ω C.F := by
  obtain ⟨f, hf, hD⟩ := hy
  exact (AddMonoidHom.mem_ker).2 (LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf hD)

theorem push_div0 {C : Cv K Ω} (s : B.ConstantPreservingAut₃ Ω C.F) {D : C.Dv} (hD : D ∈ B.DegreeZeroDivisors Ω C.F) :
    B.HDiv.push s D ∈ B.DegreeZeroDivisors Ω C.F :=
  (B.DegreeZeroDivisors.push B.placeDegreeAutInvariant_holds s ⟨D, hD⟩).2

theorem fl_add_principal_le_iff (hRa : PlaceDivisorFifthStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (L : IntermediateField K Ω) {D y : C.Dv} (hD : D ∈ B.DegreeZeroDivisors Ω C.F)
    (hy : y ∈ B.Prin Ω C.F) : C.fl (D + y) ≤ L ↔ C.fl D ≤ L := by
  obtain ⟨G, -, -, hG⟩ := hRa p K k Ω hp hU C hC L
  have hDy : D + y ∈ B.DegreeZeroDivisors Ω C.F := add_mem hD (mem_degreeZero_of_mem_principal hU hC hy)
  constructor
  · intro h
    obtain ⟨z, hz, hm⟩ := ((hG _ hDy).1).mp h
    exact ((hG _ hD).1).mpr ⟨y + z, add_mem hy hz, by rwa [← add_assoc]⟩
  · intro h
    obtain ⟨z, hz, hm⟩ := ((hG _ hD).1).mp h
    exact ((hG _ hDy).1).mpr ⟨-y + z, add_mem (neg_mem hy) hz, by
      rwa [show D + y + (-y + z) = D + z by abel]⟩

end

end PadicSections.G.Mv
