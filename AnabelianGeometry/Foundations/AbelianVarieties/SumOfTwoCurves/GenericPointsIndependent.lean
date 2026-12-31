import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.CompositumTranscendenceDegree
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.IndependentPoints
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section K

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem GenericPointsIndependent.exists_closure_point_field (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (P : C.CurvePlace₂) :
    ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ C.ptF (k0 K k Ω) P ≤ L ∧
      ∀ a ∈ L, IsAlgebraic (C.ptF (k0 K k Ω) P) a := by
  have hC0 := c0_of p K k Ω hp hU
  have htr := trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hC (k0 K k Ω) hC0.1.2 P
  obtain ⟨L, hL, hle, halg⟩ := hC0.2.2.1 _ _ htr htr
  exact ⟨L, hL, le_sup_left.trans hle, fun a ha => AlgebraicAscentPullback.alg_up (sup_le le_rfl le_rfl) (halg a ha)⟩

end K

end PadicSections.G.Mv
