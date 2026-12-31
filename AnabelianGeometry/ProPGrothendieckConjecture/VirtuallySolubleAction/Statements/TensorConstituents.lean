import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def ForAllPointPairsOnDivisor (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (U O : Subgroup Q), (Pt p (U × O) → Pt p O) → (Pt p (U × O) → Pt p O) → Prop) : Prop :=
  ForAllGroupsAndSublayers fun p _ Q _ _ _ G _ U => ∀ (O : Subgroup Q) (h : O ≤ U), IsOpen (O : Set Q) → T p Q G U O (fun Ψ => (Ψ.comp (.inl _ _)).comp (Subgroup.inclusion h)) fun Ψ => Ψ.comp (.inr _ _)
end ProPGrothendieck.VirtuallySolubleAction
