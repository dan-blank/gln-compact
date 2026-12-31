import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Layers
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Module Submodule
open scoped commutatorElement
section
variable {V R : Type} [Group V] [CommRing R] (χ : V →* R) (v c b : V → R)
def IsCupProductPrimitive : Prop := ∀ s t, b (s * t) = b s + b t + v s * χ s * c t
variable {χ v c b} {χ' : V →* R}
variable [TopologicalSpace V] [TopologicalSpace R] {N : Type} [Group N] (a : N →* MulAut V) {h : ℕ}
variable {a} [IsTopologicalRing R]
end
end ProPGrothendieck.IR.LogKillsPowerClasses
