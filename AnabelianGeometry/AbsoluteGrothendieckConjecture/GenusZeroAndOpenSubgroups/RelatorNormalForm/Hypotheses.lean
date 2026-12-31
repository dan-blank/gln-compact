import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def alternatingMatrixNormalForm : Prop := ∀ (h : ℕ) (c : Fin h → Fin h → ZMod p), (∀ i, c i i = 0) →
    (∀ i j, c i j = - c j i) →
    (∀ a : Fin h → ZMod p, (∀ j, ∑ i, a i * c i j = 0) → a = 0) →
    ∃ (g : ℕ) (A B : Fin g → Fin h → ZMod p), g + g = h ∧
      ∀ i j, c i j = ∑ k, (A k i * B k j - B k i * A k j)

def a3_AbP : Prop := ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (ι : Type) [Fintype ι] (x : ι → V),
    a3_Free p x → ∀ (w : V), (∀ l, IsHom p (⊤ : Subgroup V) l → l w = 0) →
    ∀ (A : Type) [CommGroup A] [Finite A], IsPGroup p A → ∀ (f : V →* A),
    IsLocallyConstant f → f w = 1

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
