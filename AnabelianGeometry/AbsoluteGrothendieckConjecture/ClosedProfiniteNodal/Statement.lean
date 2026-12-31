import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsOpenNormalInExtension IsQuotE)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsContinuousIsoOver)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA ProfinitePowInjective PreservesVertexGroupsAndFlagPowers IsRigidProfiniteGraph chA chF IsCurveStabilizerProfinite IsThicknessClass DIs)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsClosedSurfaceGroupExtension₂ (π : E →* Γ) {g : ℕ} (α β : Fin g → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ 2 ≤ g ∧ PreAll α β (nl π.ker)
def IsClosedSurfaceExtensionInertiaOnH2 (π : E →* Γ) {g : ℕ} (α β : Fin g → π.ker) : Prop := IsClosedSurfaceGroupExtension₂ p π α β ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧
  (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
    (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e)) ∧
  ProfiniteSurfaceLocalTheorem.Cof p (fun _ _ _ _ _ π1 => NodalSurfaceGroup.Circ π1) π
def Can (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker) (G : CuspidalGraphOfGroups π.ker k n) : Prop := ∀ N : Subgroup π.ker, IsOpenNormalInExtension p π N →
  (∀ W : Subgroup π.ker, W ∈ ClosedGroupLevels.LevelVertices₂ π x N ↔ ∃ (v : Fin (G.r + 1)) (f : π.ker), W = (cj f (G.D v) ⊓ N) ⊔ Op p N) ∧
  ∀ C : Subgroup π.ker, C ∈ ClosedGroupLevels.LevelEdges₂ π x N ↔ ∃ (e : Fin k) (f : π.ker), C = (cj f (Cyc (G.c e)) ⊓ N) ⊔ Op p N
def LeglessNodalConclusion (π : E →* Γ) {k : ℕ} (g : ℕ) (G : CuspidalGraphOfGroups π.ker k 0) : Prop := 0 < k ∧ ProfiniteNodalTheorem.Nod p π (nl π.ker) g G
end

structure LevelProperties₂ : Prop where
  lvl : ClosedGroupLevels.LevelTrees p
  one : ClosedGroupLevels.OneCaseStatement p
  tw : ClosedGroupLevels.TwistedConjugationAction p
  cmp : ClosedGroupLevels.TreeComparison p
  towerComparison₅ : ClosedGroupLevels.TowerComparison p
  rh : ClosedGroupLevels.RiemannHurwitzFormula p
  un : ClosedGroupLevels.LevelExtensionStatement p
  nde : ClosedGroupLevels.LevelNodeIffTree p
  below : ClosedGroupLevels.NodeBelowLevel p
  nodeAboveLevel₂ : ClosedGroupLevels.NodeAboveLevel p
  f : ClosedGroupLevels.AuxiliaryLevelStatement p

def ClosedNodalTheoremCofinalNodes : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    ClosedGroupLevels.IsClosedSurfaceWeightExtension p π α β (nl π.ker) → ClosedGroupLevels.HoldsOnCofinalNormalSubgroups π → ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G
end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
