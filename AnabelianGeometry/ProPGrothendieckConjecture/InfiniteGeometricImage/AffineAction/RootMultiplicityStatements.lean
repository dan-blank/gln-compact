import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (X : Subgroup Y.Q → Subgroup Y.Q) (t s : MulAut Y.Q) (O : Subgroup Y.Q)
abbrev RelativeTowerStep (i : ℕ) : Subgroup O := (FrattiniTowerStep X O i).subgroupOf O
def IsDualityPairingFamily (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I U y = l) ∧ (∀ y z, I U y z = -I U z y) ∧ (∀ k q, HasMultiplier₂ k q → C.IsOpenInvariant k U → ∀ y z, I U (k y) (k z) = q * I U y z) ∧
  (∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ y ∈ O, C.IsNormOfForm U O (I U y) (I O y)) ∧ ∀ h (a b : Fin h → U), IsProPSurfaceGroup p a b → ∃ e : ℤ_[p]ˣ, ∀ y z, I U y z = e * ∑ i, (I U y (a i) * I U z (b i) - I U y (b i) * I U z (a i))
def ImageRootWeightZeroSubgroup (U : Subgroup Y.Q) : Subgroup Y.Q := .closure {y ∈ U | ∀ l : Y.Q → ℂ_[p], lg t l = 0 → (∀ z, IsRootDifference (zpowers t) U z → l z = 0) → (∀ m, ∃ l', IsZeroExtendedHom U l' ∧ l = (lg s)^[m] l') → l y = 0}
def LongBlocksRootsSpan (L M : ℂ_[p]) (k : ℕ) : Prop := k ≠ 0 ∧ M = (k + 2) * L ∧ (∃ U, IsOpenCharacteristicSubgroup U ∧ ∃ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l ∧ lg t l ≠ 0) ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg t)^[k + 1] l = 0 ∧ HasGeneralizedWeight s L ((lg t)^[k] l) ∧
  ((∀ y, IsRootDifference (zpowers t) U y → (lg t)^[k] l y = 0) → (lg t)^[k] l = 0) ∧ ((lg t)^[k] l = 0 → ∃ l', IsZeroExtendedHom U l' ∧ lg t l = lg t (lg t l'))
variable {X O} (L : ℂ_[p]) {σ : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k) (u : MulAut Y.Q) (π : Y.Q → Γ.M)
end
end ProPGrothendieck.SO.A.B
