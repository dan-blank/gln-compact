import Mathlib
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueKernel
import AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem divisor_deg_eq_sum_of_support_subset (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (X : C.Dv) (s : Finset C.CurvePlace₂)
    (hs : X.support ⊆ s) : B.HDiv.deg X = ∑ V ∈ s, X V := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  unfold B.HDiv.deg
  rw [Finsupp.sum_of_support_subset X hs (fun V n => n * (V.deg : ℤ)) (fun _ _ => zero_mul _)]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [PadicSections.G.K.placesDegreeOneOverAlgClosed_holds Ω C.F hC.1 V]; simp

end

end PadicSections.G.Mv
