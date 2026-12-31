import Results.AllFields.NormalCrossings.Krull
import Functoriality.SmallRank.Schemes.TopForms.Statement

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace MainClauses.ArithmeticGeometry.SchemeModifications

theorem components : St_components := by
  intro κ _ Z z _ _ C hC
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := { __ := LocallyOfFiniteType.isLocallyNoetherian z }
  have : Finite (irreducibleComponents Z) := NoetherianSpace.finite_irreducibleComponents
  exact PerfectRingCohomology.T.comp_open (PerfectRingCohomology.T.stalk_dom z) (fun C : irreducibleComponents Z => C.1) (fun C => C.2)
    (fun x => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩) ⟨C, hC⟩

end MainClauses.ArithmeticGeometry.SchemeModifications
