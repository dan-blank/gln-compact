import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.PointsStatement

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP

def GeometricFixedHasPowerInCompositum : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ r : HE.Cl K, (∀ g : HE.GK K, FixesConstants₂ p g → g r = r) →
      ∃ N : ℕ, r ^ (p ^ N) ∈ ConstantFieldCompositum₃ ka' K

end CrossedMapsToPoints
end G
end PadicSections
