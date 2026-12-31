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
section
variable {p : ℕ} [Fact p.Prime] (Y : InertiaTripod p) (δ : (Y.H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
abbrev InertiaTripod.x (i : Fin 3) : Y.T := Y.S.c i (ofAdd 1)
variable {Y}
def Zn (N : OpenNormalSubgroup Y.T) (F : Y.T → ℂ_[p]) : Prop := Continuous F ∧ F 1 = 0 ∧ ∀ n ∈ N, ∀ y, F (n * y) = F n + F y
end
end ProPGrothendieck.IR.J2
