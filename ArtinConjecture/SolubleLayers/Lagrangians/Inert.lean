import ArtinConjecture.SolubleLayers.Lagrangians.MixedModel
import ForMathlib.Compatibility.Lemmas
import ArtinConjecture.SolubleLayers.Lagrangians.OrthogonalSums
import ArtinConjecture.SolubleLayers.Lagrangians.Cocycle
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]
  {Ω' M : Type} [AddCommGroup Ω'] [Module R Ω'] [AddCommGroup M] [Module R M] {ψ : Psi F R}
  (T : Tens F W V E) (H : Heis E Ω ψ) (H' : Heis W Ω' ψ) {a : unitary F → Ω} {a' : unitary F → Ω'} {b : ℕ}
open TensorProduct

instance instIsCyclicSubtypeMemSubmonoidUnitary : IsCyclic (unitary F) := isCyclic_of_injective Unitary.toUnits Unitary.toUnits_injective
instance : Finite (Uni F V) := .of_injective (fun g => (g.1 : V → V)) fun _ _ h => Uni.ext (congrFun h)

variable (hW : finrank F W = 2 * b + 1) (hV : finrank F V = 2 * b + 1) (ha : Cocycle H.S a) (ha' : Cocycle H'.S a')
include hW hV ha ha'

end ArtinSoluble.T.Weil
