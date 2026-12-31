import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroTypeResidueChar

theorem int_mem {K : Type} [Field K] (u : ValuationSubring (HE.Cl K)) (x : HE.Cl K)
    (hx : IsIntegral ℤ x) : x ∈ u := by
  have hx' : IsIntegral u x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  rw [← hy]; exact y.2

end GenusZeroTypeResidueChar

end G
end PadicSections
