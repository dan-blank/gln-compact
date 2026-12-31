import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Main

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (Dist NN EigenclassElements)
open AbsoluteGrothendieck.ScaledProcyclicMoments (IsChr HasCosetGrowthOrder HasIntegralCharacterTransform)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (cH)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
structure InertiaTripod (p : ℕ) [Fact p.Prime] where
  H : Subgroup (padicInertiaSubgroup p)
  T : Type
  [t1 : Group T] [t2 : TopologicalSpace T] [t3 : Pf T]
  S : CuspidalExtension.ProPSurfaceGroup p 0 3 T
  τ : H →* MulAut T
  η : H →* ℤ_[p]ˣ
  odd : p ≠ 2
  op : IsOpen (H : Set (padicInertiaSubgroup p))
  ct : (Continuous fun z : H × T => τ z.1 z.2) ∧ Continuous η
  ex : ∀ e i, IsConj (S.c i (ofAdd (η e : ℤ_[p]))) (τ e (S.c i (ofAdd 1)))
attribute [instance] InertiaTripod.t1 InertiaTripod.t2 InertiaTripod.t3
end ProPGrothendieck.IR.J2
