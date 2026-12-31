import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SchreierFreeProP : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → IsFreeProP p (⊤ : Subgroup F) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → IsFreeProP p V

def SchreierSurfaceProP : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) →
    ∀ V : Subgroup F, IsOpen (V : Set F) → Surf p V

def FreeProPGroupExists : Prop :=
  ∀ h : ℕ, ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (x : Fin h → (⊤ : Subgroup F)), ProP p F ∧ FreeSys p ⊤ h x

def SurfaceProPGroupExists : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
    (a b : Fin g → (⊤ : Subgroup F)), ProP p F ∧ SurfSys p ⊤ g a b

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
