import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupFiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace InertiaConjugationOpen

variable {K : Type} [Field K]

theorem inert_conj (g i : HE.GK K) (w : ValuationSubring (HE.Cl K)) (h : HE.InertAt i w) :
    HE.InertAt (g * i * g⁻¹) (HE.act g w) := by
  obtain ⟨h1, h2⟩ := h
  have hm : ∀ b, b ∈ HE.act g w ↔ g.symm b ∈ w := fun b => Iff.rfl
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [hm, hm]
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact h1 _
  · have ha' : g.symm a ∈ w := (hm a).1 ha
    have := h2 _ ha'
    have e := comap_valuation_lt_one_iff_map (g.symm : HE.Cl K →+* HE.Cl K) w ((g * i * g⁻¹) a - a)
    change (HE.act g w).valuation _ < 1 ↔ _ at e
    rw [e]
    simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using this

end InertiaConjugationOpen
end G
end PadicSections
