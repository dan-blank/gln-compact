import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.FunctionsOverBaseAlgebra

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem algebraMap_mem_functionsOver_baseField {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (c : k) :
    algebraMap Ω C.F (algebraMap k Ω c) ∈ C.FunctionSubfieldOver (k0 k k Ω) :=
  Subfield.subset_closure (Or.inr ⟨algebraMap k Ω c, (AlgHom.mem_fieldRange).2 ⟨c, rfl⟩, rfl⟩)

abbrev baseFunctionsAlgebra {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) : Algebra k ↥(C.FunctionSubfieldOver (k0 k k Ω)) :=
  RingHom.toAlgebra (((algebraMap Ω C.F).comp (algebraMap k Ω)).codRestrict (C.FunctionSubfieldOver (k0 k k Ω)).toSubsemiring
    (fun c => algebraMap_mem_functionsOver_baseField C c))

end PadicSections.G.FunctionsOverBaseAlgebra
