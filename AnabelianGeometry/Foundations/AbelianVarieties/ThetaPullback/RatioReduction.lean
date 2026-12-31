import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.RatioRationality
import AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaRatioReduction

open ThetaCubeIdentity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem constantField_closed {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  have h := BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hU.2.1.2 hU.2.1.1
  exact ⟨h.1, by unfold k0; rw [h.2]; exact Cardinal.aleph0_pos⟩

end ThetaRatioReduction

end PadicSections.G.Mv
