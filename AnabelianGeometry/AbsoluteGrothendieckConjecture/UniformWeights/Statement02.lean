import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Hyp {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ) : Prop :=
  GalHypS p H0 F ρ ∧ SurfSys p ⊤ g a b ∧ InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b ∧ SenWeightsSurfaceGroups.Unif p ρ s

def DemushkinQuotientIsSurfaceGroupFormNonzero {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) : Prop :=
  (∃ g : ℕ, IsProPSurfaceQuotient p V (TowerIntersection p ρ V) g) ∧ ∃ (g : ℕ) (a b : Fin g → V) (l l' : F → ℤ_[p]), SurfSys p V g a b ∧
    IsContinuousHomKilling p V (TowerIntersection p ρ V) l ∧ IsContinuousHomKilling p V (TowerIntersection p ρ V) l' ∧ om p a b l l' ≠ 0

def DemushkinAllQuotientsSurfaceGroups : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    NoNeg p ρ → (∃ k : ℤ, k < 0 ∧ s k ≠ 0) → ∀ V : Subgroup F, IsOpen (V : Set F) → DemushkinQuotientIsSurfaceGroupFormNonzero p ρ V

def FullTowerIsCurveTower : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s →
    NoNeg p ρ → (∀ V : Subgroup F, IsOpen (V : Set F) → DemushkinQuotientIsSurfaceGroupFormNonzero p ρ V) → ∀ k : ℤ, k < 0 → s k = 0

end
end AbsoluteGrothendieck.UniformWeights
