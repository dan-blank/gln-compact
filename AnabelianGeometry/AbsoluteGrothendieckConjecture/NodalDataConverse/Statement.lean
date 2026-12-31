import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Defs

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ReMarking : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (u : ℤ_[p]ˣ), ProP p F →
    MarkSys p α β x → ∃ (α' β' : Fin g → F) (x' : Fin n → F), MarkSys p α' β' x' ∧
      ∀ c : Fin n, ∃ w : F, IsPadicPower₄ p (x c) u w ∧ IsConj w (x' c)
def GroupProperty : Prop := p ≠ 2 → ∀ (k n : ℕ) (S : NodalGraphShape k n) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] [∀ v : Fin (S.r + 1), CompactSpace (D v)]
    [∀ v : Fin (S.r + 1), T2Space (D v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (D v)]
    (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v), S.IsStableConnectedWithLeg → ProPVertexGroupsMarked p y α β →
    (∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F ∧ IsProPFundamentalGroup p y i t) ∧
    ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F), ProP p F → IsProPFundamentalGroup p y i t →
      (∀ v : Fin (S.r + 1), Function.Injective (i v)) ∧ ∃ (g : ℕ) (α' β' : Fin g → F) (x : Fin n → F),
        MarkSys p α' β' x ∧ (grd y α β i t).gr.Good p x g

end
end AbsoluteGrothendieck.NodalDataConverse
