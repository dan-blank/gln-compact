import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

namespace ProPGrothendieck.SO.A
open Multiplicative
def IsInfiniteTwistedPairMultiplier {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (τ : Multiplicative ℤ_[p] →* MulAut Y.Q) (s : MulAut Y.Q) (q u : ℤ_[p]ˣ) : Prop := (Continuous fun z : _ × Y.Q => τ z.1 z.2) ∧ HasMultiplier₂ s u ∧ ¬ IsOfFinOrder q ∧
  s * τ (ofAdd 1) * s⁻¹ * (τ (ofAdd q.1))⁻¹ ∈ In Y ∧ ∀ n : ℕ, n ≠ 0 → τ (ofAdd 1) ^ n ∉ In Y
def L0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∨ (⊤ : IntermediateField ℚ K).FG → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π ↔ SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j)
end ProPGrothendieck.SO.A
