import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Pairing

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
variable {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u S : MulAut Y.Q} {υ : Multiplicative ℤ_[p] →* MulAut Y.Q} {η : Y.Q} {q μ : ℤ_[p]ˣ} {k : ℕ}
structure mdD (X : Subgroup Y.Q → Subgroup Y.Q) (O : Subgroup Y.Q) (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (u S : MulAut Y.Q) (υ : Multiplicative ℤ_[p] →* MulAut Y.Q) (η : Y.Q) (q μ : ℤ_[p]ˣ) (k : ℕ) : Prop
    extends mdB X O I where
  mo : ∀ i j, i ≤ j → FrattiniTowerStep X O j ≤ FrattiniTowerStep X O i
  hu : HasMultiplier₂ u 1
  eu : ∀ i, IsOpenInvariant u (FrattiniTowerStep X O i)
  nu : ∀ i (l : Y.Q → ℂ_[p]), IsZeroExtendedHom (FrattiniTowerStep X O i) l → ((pb u - 1) ^ (k + 1)) l = 0
  hS : HasMultiplier₂ S μ
  eS : ∀ i, IsOpenInvariant S (FrattiniTowerStep X O i)
  cυ : Continuous fun z : Multiplicative ℤ_[p] × Y.Q => υ z.1 z.2
  υ1 : υ (ofAdd 1) = u
  kυ : ∀ z, ∀ w ∈ O, υ z w * w⁻¹ ∈ FrattiniTowerIntersection X O
  eυ : ∀ z i, IsOpenInvariant (υ z) (FrattiniTowerStep X O i)
  rel : S * u = conj η * υ (ofAdd q.1) * S
  ηH : η ∈ FrattiniTowerIntersection X O
end ProPGrothendieck.SO.A.B
