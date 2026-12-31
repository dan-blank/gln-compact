import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.LocalExponentExistence
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ImageOfIdealPowers
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceDimension

noncomputable section

namespace PadicSections
namespace G
namespace KappaAtInfinityAndFinitePoints

open InverseFrobeniusLinearOrders DiscretePlaceValuationBounds PsiLocalImage

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem tr {p : ℕ} [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (DC : PsiSemilinearData.Dat C p) (hrel : ∀ c : C, ((PsiSemilinearData.psi DC c : C) : Kt) = PsiSemilinearData.psi Dp (c : Kt))
    (P : B.HPlace k0 C) (ka : ℤ)
    (hl : ∀ j : ℤ, PsiSemilinearData.psi DC '' {x | OrderAtLeast₃ P.1 x j} = {x | OrderAtLeast₃ P.1 x ⌈((j + ka : ℤ) : ℚ) / p⌉}) :
    KaP p C Dp P ka := by
  intro j
  ext x
  constructor
  · rintro ⟨x0, ⟨c, rfl, hc⟩, rfl⟩
    have h3 : PsiSemilinearData.psi DC c ∈ PsiSemilinearData.psi DC '' {x | OrderAtLeast₃ P.1 x j} := ⟨c, hc, rfl⟩
    rw [hl j] at h3
    exact ⟨PsiSemilinearData.psi DC c, hrel c, h3⟩
  · rintro ⟨c, rfl, hc⟩
    have h3 : c ∈ PsiSemilinearData.psi DC '' {x | OrderAtLeast₃ P.1 x j} := by rw [hl j]; exact hc
    obtain ⟨c0, hc0, hc0e⟩ := h3
    refine ⟨c0, ⟨c0, rfl, hc0⟩, ?_⟩
    rw [← hrel c0]
    exact congrArg Subtype.val hc0e

end KappaAtInfinityAndFinitePoints
end G
end PadicSections
