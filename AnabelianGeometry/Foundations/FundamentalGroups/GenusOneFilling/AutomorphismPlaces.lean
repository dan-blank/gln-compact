import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerInclusion
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerMonotonicity
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusSubtowerRestriction

open B CompatibleAutomorphismTransport TowerTransport₂

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem over_iff {F : Type} [Field F] [Algebra L F] (thL : L ≃+* L) (Sx : Set (HPlace k L))
    (hS : ∀ V ∈ Sx, ∀ x, x ∈ V.1 ↔ thL x ∈ V.1) (W W' : ValuationSubring F)
    (h : ∀ x, x ∈ W'.comap (algebraMap L F) ↔ thL x ∈ W.comap (algebraMap L F)) :
    twOverSet k L Sx F W ↔ twOverSet k L Sx F W' := by
  constructor
  · rintro ⟨V, hV, he⟩
    refine ⟨V, hV, ?_⟩
    ext x
    exact (h x).trans (by rw [he]; exact (hS V hV x).symm)
  · rintro ⟨V, hV, he⟩
    refine ⟨V, hV, ?_⟩
    ext y
    have h1 := h (thL.symm y)
    rw [RingEquiv.apply_symm_apply, he] at h1
    have h2 := hS V hV (thL.symm y)
    rw [RingEquiv.apply_symm_apply] at h2
    exact h1.symm.trans h2

end FrobeniusSubtowerRestriction
end G
end PadicSections
