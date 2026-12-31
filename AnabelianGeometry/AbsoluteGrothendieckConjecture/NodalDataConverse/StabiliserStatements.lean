import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Fix_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (B : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
    [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]
    (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker)
    (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker) (t : Fin k → π.ker)
    (J : ∀ v : Fin (S.r + 1), B v →* E) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker) (g : ℕ)
    (α' β' : Fin g → π.ker) (x : Fin n → π.ker),
    (∀ v : Fin (S.r + 1), Hyp p (pr v) (α v) (β v) (fun j : Fin (S.nv v) => y v (S.ev v j)) ∧
      ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p (pr v) fun j : Fin (S.nv v) => y v (S.ev v j)) → Glued pr y Q π i t J →
    (∀ v : Fin (S.r + 1), Function.Injective (i v)) →
    E1 (grd y α β i t).gr = ⊤ ∧ (∀ (v : Fin (S.r + 1)) (γ : B v), J v γ ∈ ExtensionNormaliser π (i v).range) ∧
      ∀ v : Fin (S.r + 1), NSv p π ((grd y α β i t).D v) ((grd y α β i t).z v)
end
end AbsoluteGrothendieck.NodalDataConverse
