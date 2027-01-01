import AnabelianGeometry.Foundations.Curves.HurwitzInequality.Main
import AnabelianGeometry.Foundations.Curves.FrobeniusTwists.FiniteExtension
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Statements.FermatCovers.Systems

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open B

theorem isFunField_of_finiteDimensional {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [FiniteDimensional F L] (hk : IsAlgClosed k) (hF : IsFunField k F) : IsFunField k L := by
  obtain ⟨x, hxt, -⟩ := hF.2.1
  obtain ⟨⟨Dx, hDx⟩, hPF⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k F hF x hxt
  obtain ⟨hfdF, -⟩ := hPF Dx hDx
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {algebraMap F L x}) L := by
    rw [finrank_adjoin_simple_tower x]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  exact FunctionFieldOfFiniteExtension.funField_of_finite hk hF x hxt (Module.finite_of_finrank_pos hpos)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
