import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace MinimalSubspaceStatements

theorem k0_le {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) :
    k0 K k Ω ≤ L := by
  rintro a ⟨y, rfl⟩
  have hy : IsAlgebraic K y := by
    have := hU.2.1.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic y
  have ha : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω y) :=
    hy.algHom (IsScalarTower.toAlgHom K k Ω)
  have haL : IsAlgebraic L (IsScalarTower.toAlgHom K k Ω y) := ha.tower_top L
  have : IsAlgClosed L := hL.1
  have hirr := minpoly.irreducible haL.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible L hirr
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L _ hdeg
  change (IsScalarTower.toAlgHom K k Ω) y ∈ L
  rw [← hc]
  exact c.2

end MinimalSubspaceStatements

end PadicSections.G.Mv
