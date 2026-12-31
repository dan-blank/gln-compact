import Mathlib
import AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import AnabelianGeometry.Foundations.LFunctions.RootDuality.UnitPower
import AnabelianGeometry.Foundations.LFunctions.Poles.Pole
import AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormOfPrime
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements

noncomputable section

open scoped Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_unit_orderOf_eq (l : ℕ) [Fact l.Prime] (R : ℕ) (hR : 0 < R) :
    ∃ u : (EllAdicAlgClosure l)ˣ, orderOf u = R := by
  haveI : NeZero (R : EllAdicAlgClosure l) := ⟨by exact_mod_cast hR.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (EllAdicAlgClosure l) R
  refine ⟨(hζ.isUnit hR.ne').unit, ?_⟩
  have h2 : IsPrimitiveRoot (hζ.isUnit hR.ne').unit R := by
    rw [← IsPrimitiveRoot.coe_units_iff]; simpa using hζ
  exact h2.eq_orderOf.symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
