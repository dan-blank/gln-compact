import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.TranscendentalOverConstants

open PadicSections.G.ThetaVarieties Algebra

theorem k0_alg (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k) :
    Algebra.IsAlgebraic K (k0 K k Ω) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨c, hc⟩ := y.2
  have h1 : IsAlgebraic K (y : Ω) := by
    rw [← hc]
    exact (hk.isAlgebraic c).algHom (IsScalarTower.toAlgHom K k Ω)
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K (k0 K k Ω) Ω) Subtype.val_injective).mp h1

end PadicSections.G.TranscendentalOverConstants
