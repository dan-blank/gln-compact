import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.Statement
import AnabelianGeometry.TameKummerData.MarkedActionsRankTwo
import AnabelianGeometry.TameKummerData.MetabelianModel.PowerSeriesExample
import AnabelianGeometry.TameKummerData.PowerSeriesIntegrality.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import AnabelianGeometry.TameKummerData.MagnusAlgebra.FreeProPGroupLemmas
import AnabelianGeometry.TameKummerData.MagnusAlgebra.SubstitutionCoefficients

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev cyclotomicCharRestrict (H0 : Subgroup (padicInertiaSubgroup p)) : H0 →* ℤ_[p]ˣ := (inertiaCyclotomicChar p).comp H0.subtype

abbrev padicIntPowerSeriesTwo : Type := MvPowerSeries (Fin 2) ℤ_[p]

def isMagnusModelIso {F : Type} [Group F] [TopologicalSpace F] (x y : F)
    (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2)) : Prop :=
  (∀ u, Φ u ∈ TameKummerData.NoncommPadicPowerSeries.F p (Fin 2)) ∧ (∀ g ∈ TameKummerData.NoncommPadicPowerSeries.F p (Fin 2), ∃ u, Φ u = g) ∧
  Function.Injective Φ ∧ Φ 1 = (TameKummerData.NoncommPadicPowerSeries.one : TameKummerData.NoncommPadicPowerSeries p (Fin 2)) ∧
  (∀ u v, Φ (u * v) = TameKummerData.NoncommPadicPowerSeries.mul (Φ u) (Φ v)) ∧ (∀ u, Φ u⁻¹ = TameKummerData.NoncommPadicPowerSeries.inv (Φ u)) ∧
  Φ x = TameKummerData.NoncommPadicPowerSeries.gen (0 : Fin 2) ∧ Φ y = TameKummerData.NoncommPadicPowerSeries.gen (1 : Fin 2) ∧
  Φ (x * y)⁻¹ = (TameKummerData.twoFiniteCusps.xoo p : TameKummerData.NoncommPadicPowerSeries p (Fin 2)) ∧
  (∀ w : List (Fin 2), Continuous fun u => Φ u w) ∧
  ∀ A : F →* F, Continuous A → ∀ u,
    Φ (A u) = TameKummerData.NoncommPadicPowerSeries.subst (fun c : Fin 2 => Φ (A (![x, y] c))) (Φ u)

def freeProPMagnusModel : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (x y : F), isFreeProPOnPair p F x y →
      ∃ Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2), isMagnusModelIso p x y Φ

def isNormalisedAction {G : Type} [Group G] (chi : G →* ℤ_[p]ˣ) (ρJ : G → TameKummerData.twoFiniteCusps.End' p) : Prop :=
  ∀ σ : G, ∃ a ∈ TameKummerData.NoncommPadicPowerSeries.F p (Fin 2),
    ρJ σ (TameKummerData.NoncommPadicPowerSeries.gen (1 : Fin 2)) =
      TameKummerData.NoncommPadicPowerSeries.conj a (TameKummerData.NoncommPadicPowerSeries.padicIntPow (TameKummerData.NoncommPadicPowerSeries.gen (1 : Fin 2)) (chi σ : ℤ_[p])) ∧
    a [0] = 0

def normalisationTransport : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F)
    (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2)),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMagnusModelIso p x y Φ →
    ∃ (γ : H0 → F) (ρJ : H0 → TameKummerData.twoFiniteCusps.End' p), TameKummerData.twoFiniteCusps.Marked (cyclotomicCharRestrict p H0) ⊤ ρJ ∧
      isNormalisedAction p (cyclotomicCharRestrict p H0) ρJ ∧ ∀ σ u, ρJ σ (Φ u) = Φ (γ σ * ρ σ u * (γ σ)⁻¹)

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
