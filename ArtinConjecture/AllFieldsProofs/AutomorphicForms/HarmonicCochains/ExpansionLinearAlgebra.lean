import Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
set_option autoImplicit false
open scoped Topology Classical InnerProductSpace
open LocalHarmonicAnalysis SimpleTraceFormula SymplecticTransfer
open UnitaryBaseChange.FlathDecompositionLemmas
open ContinuousLinearMap (adjoint)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassExp

section flath
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E}
  (hZ : π.IrrSub Z) {X : URep G1} {Q : Type} [Finite Q] {C : Submodule ℂ (Q → X.E)} {I : Type}
  (b : Module.Basis I ℂ C)

def th : (I →₀ JSp X (ur hZ.irreducibleSubrep) j1 j2) →ₗ[ℂ] (Q → π.E) :=
  Finsupp.lsum ℂ fun i =>
    ({ toFun := fun T q => lf hZ T ((b i).1 q)
       map_add' := fun T T' => funext fun q => by rw [lift_add₂]; rfl
       map_smul' := fun c T => funext fun q => by rw [lift_smul₂]; rfl } :
      JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] (Q → π.E))

variable {f : Gen2 j1 j2} {ip : JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ⋆[ℂ] JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] ℂ}
  (P : FlathSmoothTensorDecomposition f (ur hZ.irreducibleSubrep) X ip)
include P

omit P in
def expansionLiftEvalAt (v : X.E) : JSp X (ur hZ.irreducibleSubrep) j1 j2 →ₗ[ℂ] π.E where
  toFun T := lf hZ T v
  map_add' T T' := by rw [lift_add₂]; rfl
  map_smul' c T := by rw [lift_smul₂]; rfl

end flath
end ArtinAllFieldsLemmas.JO3_d11_ClassExp
