import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem baseField_le_of_closed {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hum : IsUniversalDomain p K k Ω) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) :
    k0 K k Ω ≤ L := by
  rintro _ ⟨y, rfl⟩
  have : IsAlgClosed L := hL.1
  have hy : IsIntegral K y := (hum.2.1.isAlgebraic.isAlgebraic y).isIntegral
  have hi : IsIntegral L ((IsScalarTower.toAlgHom K k Ω) y) :=
    (hy.map (IsScalarTower.toAlgHom K k Ω)).tower_top
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one L _
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hi))
  change (IsScalarTower.toAlgHom K k Ω) y ∈ L
  rw [← hz]
  exact z.2

theorem exists_dual_of_linearIndependent {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω}
    {N : ℕ} {r : Fin N → Ω} (hli : LinearIndependent M r) (i : Fin N) :
    ∃ π : Ω →ₗ[M] M, ∀ j, π (r j) = if j = i then 1 else 0 := by
  let b := Module.Basis.span hli
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.coord i)
  refine ⟨g, fun j => ?_⟩
  have h1 : g (r j) = (g.comp (Submodule.span M (Set.range r)).subtype) (b j) := by
    simp [b, Module.Basis.span_apply]
  rw [h1, hg, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end PadicSections.G.Mv
