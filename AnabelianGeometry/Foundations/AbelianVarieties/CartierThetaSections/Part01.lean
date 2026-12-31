import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem baseConstantField_closed_of_universal {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hum : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  have hh := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hum.2.1.isAlgebraic hum.2.1.isAlgClosed
  refine ⟨hh.1, ?_⟩
  change Algebra.trdeg K (IsScalarTower.toAlgHom K k Ω).fieldRange < Cardinal.aleph0
  rw [hh.2]; exact Cardinal.aleph0_pos

end PadicSections.G.Mv
