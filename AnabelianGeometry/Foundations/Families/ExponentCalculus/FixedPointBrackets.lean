import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.SupportedElements

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace BracketAtFixedPoints

open SupportedGroupRingBracket

variable (X : ExponentCalculusContext p l n π)

theorem congr {N : ℕ} {φ ψ : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N) → UnitsGroupRing₂}
    (hφ : φ ∈ SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N) (hs : ∀ t, ψ t ∈ ppS X.PP)
    (ha : ∀ᶠ o in X.AF, ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N),
      (⟨tsub X.C X.PL X.Gla X.m X.b t, fun j => furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t (Fin.castAdd N j)⟩ :
        (s : {s // s ∈ X.PL}) × (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1))) = o →
      uMap X.PP (ψ t) = uMap X.PP (φ t)) : ψ ∈ SupportedFixedPointFunctions X.C X.PL X.Gla X.m X.b X.PP X.RR X.r₀ X.AF N := by
  obtain ⟨-, e, he, hev⟩ := hφ
  refine ⟨fun t => hs t, e, he, ?_⟩
  filter_upwards [hev, ha] with o h1 h2 t ht hto
  rw [h2 t ht hto, h1 t ht hto]

end BracketAtFixedPoints
end HR
end G
end PadicSections
