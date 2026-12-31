import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.WreathProduct
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.InnerModuloSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.Kernel

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
structure TowerLevelData₂ (I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]) (U H : Subgroup Y.Q) (t s u : MulAut Y.Q) (L : ℂ_[p]) (k : ℕ) (Rp : Set Y.Q) (G : Subgroup (MulAut Y.Q)) : Prop where
  pa : IsDualityPairingFamily I
  o : IsOpen (U : Set Y.Q)
  HU : H ≤ U
  ad : AdK p G
  tG : t ∈ G
  sG : s ∈ G
  pt : IsFrattiniTrivial p t
  ps : IsFrattiniTrivial p s
  ht : HasMultiplier₂ t 1
  hs : ∃ v, HasMultiplier₂ s v ∧ lm p (zC p v) = (k + 2) * L
  L0 : L ≠ 0
  k0 : k ≠ 0
  bk : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (lg t)^[k + 1] l = 0 ∧ HasGeneralizedWeight s L ((lg t)^[k] l) ∧ ((∀ y, IsRootDifference (zpowers t) U y → (lg t)^[k] l y = 0) → (lg t)^[k] l = 0) ∧ ((lg t)^[k] l = 0 → ∃ l', IsZeroExtendedHom U l' ∧ lg t l = lg t (lg t l'))
  fr : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (zpowers t) U y → lg t l = 0 → lg s l y = L * l y
  hu : HasMultiplier₂ u 1
  cu : Continuous ⇑u⁻¹
  eu : IsOpenInvariant u U
  lu : ∃ Nu, IsUnipotentLogarithm U u Nu
  nu : ∃ n : ℕ, n ≠ 0 ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg u l = (n : ℂ_[p]) • lg t l
  uH : ∀ y ∈ H, u y ∈ H ∧ u⁻¹ y ∈ H
  SubgroupLeWeightZero : H ≤ ImageRootWeightZeroSubgroup t s U
  RH : Rp ⊆ H
  rs : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t l = 0 → (∀ r ∈ Rp, l r = 0) → ∀ z, IsRootDifference (zpowers t) U z → l z = 0
variable {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U H : Subgroup Y.Q} {t s u : MulAut Y.Q} {L : ℂ_[p]} {k : ℕ} {Rp : Set Y.Q} {G : Subgroup (MulAut Y.Q)}
variable {W : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (sk : ∀ f g, W f g = -W g f) (ev : ∀ l, IsZeroExtendedHom U l → ∀ z, W l (zC p ∘ I U z) = l z)
  (ct : ∀ (f g : ℕ → Y.Q → ℂ_[p]) f' g', (∀ y, Tendsto (f · y) atTop (𝓝 (f' y))) → (∀ y, Tendsto (g · y) atTop (𝓝 (g' y))) → Tendsto (fun j => W (f j) (g j)) atTop (𝓝 (W f' g')))
variable (S : TowerLevelData₂ I U H t s u L k Rp G)
end ProPGrothendieck.SO.A.B
