import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Statement

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ExistsCompleteCurveInstance : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (h : Fin (S.r + 1) → ℤ_[p]ˣ)
    (θ : Fin k → Γ → ℤ_[p]), (∀ v : Fin (S.r + 1), S.gv v = 0) → (∀ e : Fin k, Coc (θ e)) →
    ∃ δ : Dat p Γ S, δ.IsFieldNodalDatum ∧ δ.h = h ∧ δ.θ = θ
end
end AbsoluteGrothendieck.NodalDataConverse
