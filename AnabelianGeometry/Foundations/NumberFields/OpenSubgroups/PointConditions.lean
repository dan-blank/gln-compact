import Mathlib
import AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.FixedFieldStatements
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement
def UnramifiedOffSetKernel (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ (∃ m : ℕ, U.index = 2 ^ m) ∧
    ∀ u, TwoAdicTowerPoints.IsOddPlace u → pu W u ∉ St → ∀ g : W, HE.InertAt g.1 u → g ∈ U), U

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) :
    (UnramifiedOffSetKernel W St).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

end RealQuadraticModularity
end G
end PadicSections
