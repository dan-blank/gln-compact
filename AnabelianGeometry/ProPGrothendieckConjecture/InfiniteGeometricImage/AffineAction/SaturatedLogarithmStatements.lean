import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (D : Subgroup (MulAut Y.Q)) (U : Subgroup Y.Q)
def SaturatedLogarithmImage : Subgroup Y.Q := .closure {y ∈ U | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ t ∈ D, lg t l = 0) → l y = 0}
def IsRootDifference (y : Y.Q) : Prop := ∃ t ∈ D, ∃ (r : ℕ) (c : Fin r → U) (i j : Fin r), (∃ N, IsUnipotentLogarithm U t N) ∧ Kb U t (SaturatedLogarithmImage D U) ∧ SO.U.HasRootsOnCharacters U t (SaturatedLogarithmImage D U) c ∧ y = c i * (c j)⁻¹
def Mx (k : ℕ) : Prop := ∀ n, n ≤ k ↔ ∃ U, IsOpenCharacteristicSubgroup U ∧ ∃ (w : List D) (l : Y.Q → ℂ_[p]), w.length = n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0
end
def ForallAutomorphismPairWithLogs (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), (_ _ : MulAut Y.Q) → (_ _ : ℂ_[p]) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ τ (s : MulAut Y.Q) q u, IsInfiniteTwistedPairMultiplier τ s q u → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1)) → ‖(q : ℤ_[p]) - 1‖ < 1 →
  T p Y (τ (ofAdd 1)) s (lm p (zC p q)) (lm p (zC p u))
def AffineActionFrame : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L _ => L ≠ 0 ∧ HasMultiplier₂ t 1 ∧ IsVirtuallyUnipotentOnLayers (.zpowers t) ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧
  ∀ y, IsRootDifference (.zpowers t) U y → lg t l = 0 → lg s l y = L * l y
def RootsMapOntoRoots : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (k : MulAut Y.Q) (U U' B B' : Subgroup Y.Q), U' ≤ U → B' ≤ B → IsOpen (U' : Set Y.Q) → SO.U.IsSaturatedLatticePreimage U B → SO.U.IsSaturatedLatticePreimage U' B' → SO.U.PrimePowerUnipotentOnLayers k → ∀ N r r' (c : Fin r → U) (c' : Fin r' → U'), IsUnipotentLogarithm U' k N → Kb U k B → Kb U' k B' →
  SO.U.HasRootsOnCharacters U k B c → SO.U.HasRootsOnCharacters U' k B' c' → B ≠ U → (∀ i, ∃ j, (c i : Y.Q)⁻¹ * c' j ∈ B) ∧ ∀ j, ∃ i, (c i : Y.Q)⁻¹ * c' j ∈ B
end ProPGrothendieck.SO.A
