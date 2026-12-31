import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd Dat Real IsProPFundamentalGroup ProPUniversalProperty ProPVertexGroupsMarked grd Glued IsEdgeExtension IsProPMarkedCurveGroup IdentifiesCurve NSv Coc)
open AbsoluteGrothendieck.MarkedExtensionEquivalence (Fam Mor GaloisNodalDatum Keeps IsMor RealizesGaloisNodalDatum LcS CarriesThicknessClassesToTwists KummerClassesCorrespond Std cor graphOfGroupsMap₂ Emb)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ IsContinuousIsoOver)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p}
def IsStableConnectedLegless {k : ℕ} (S : NodalGraphShape k 0) : Prop := 0 < k ∧ (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) ∧
  ∀ A : Set (Fin (S.r + 1)), 0 ∈ A → (∀ e : Fin k, S.vo e ∈ A ↔ S.vt e ∈ A) → ∀ v : Fin (S.r + 1), v ∈ A
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {k k' n : ℕ} {S : NodalGraphShape k n} {S' : NodalGraphShape k' n}
end

structure ClE (Γ : Subgroup (padicAbsGaloisGroup p)) where
  E : Type
  [i1 : Group E]
  [i2 : TopologicalSpace E]
  [i3 : IsTopologicalGroup E]
  [i4 : CompactSpace E]
  [i5 : T2Space E]
  [i6 : TotallyDisconnectedSpace E]
  π : E →* Γ
  g : ℕ
  a : Fin g → (⊤ : Subgroup π.ker)
  b : Fin g → (⊤ : Subgroup π.ker)
  hyp : IsCyclotomicSurfaceExtension p π a b
  node : HasNode π
attribute [instance] ClE.i1 ClE.i2 ClE.i3 ClE.i4 ClE.i5 ClE.i6

def LeglessGraphFundamentalGroup : Prop := p ≠ 2 → ∀ (k : ℕ) (S : NodalGraphShape k 0) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v), IsStableConnectedLegless S → ProPVertexGroupsMarked p y α β →
    (∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F ∧ IsProPFundamentalGroup p y i t) ∧
    ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F → IsProPFundamentalGroup p y i t →
      (∀ v : Fin (S.r + 1), Function.Injective (i v)) ∧ ∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
        SurfSys p ⊤ g a b ∧ (grd y α β i t).gr.Good p (nl F) g
def NodalExtensionExistsOfDatum : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k : ℕ) (S : NodalGraphShape k 0) (δ : Dat p Γ S) (ε : ℕ → Qb p),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → IsStableConnectedLegless S → δ.IsFieldNodalDatum → CurveSurfaceGroup.Eps p ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker))
      (A : Grd π.ker S) (C : Cvs A.gr), IsCyclotomicSurfaceExtension p π a b ∧ HasNode π ∧ A.gr.Good p (nl π.ker) g ∧
      Nodes π (nl π.ker) A.gr.c ∧ E1 A.gr = ⊤ ∧ Real A C ε δ
def NodeGivesCircleWithSection : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsCyclotomicSurfaceExtension p π a b → HasNode π → IsInertiaCyclotomicSurfaceExtension p π a b ∧ Circ π
def ClosedNodalExtensionsExist : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (a b : Fin g → (⊤ : Subgroup π.ker)),
      IsCyclotomicSurfaceExtension p π a b ∧ HasNode π ∧ IsInertiaCyclotomicSurfaceExtension p π a b ∧ Circ π
end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
