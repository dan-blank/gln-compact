import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Multiplicative
section
variable {Q C : Type} [Group Q] [TopologicalSpace Q] [Field C] [TopologicalSpace C]
variable {ψ ψ' : Q →* C} {c c' : Q → C} {y t x : Q}
variable [IsTopologicalGroup Q]
abbrev closedPairSubgroup (y t : Q) : Subgroup Q := (Subgroup.closure {y, t}).topologicalClosure
variable [T2Space C]
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {y t : Q}
variable {ψ : Q →* ℂ_[p]} {c : Q → ℂ_[p]} {n : ℕ}
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
