import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (D : Subgroup Z.E) (χ : Z.E →* ℤ_[p]ˣ)
def IsOuterHomologyQuotient {n : ℕ} (μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := Continuous μ ∧ ∃ (P : OpenNormalSubgroup Z.E) (f : Z.E → Fin n → ℚ_[p]), ContinuousOn f ↑(D ⊓ P.toSubgroup) ∧ Submodule.span ℚ_[p] (f '' ↑(D ⊓ P.toSubgroup)) = ⊤ ∧
  ∀ d ∈ D ⊓ P.toSubgroup, (∀ d' ∈ D ⊓ P.toSubgroup, f (d * d') = f d + f d') ∧ (∀ e, f (e * d * e⁻¹) = μ e *ᵥ f d) ∧ (Z.κ d ∈ In Y → f d = 0)
def IsCyclotomicWeightSubgroup : Prop := IsClosed (D : Set Z.E) ∧ D.Normal ∧ Z.j.range ≤ D ∧ D ≤ χ.ker ∧ Continuous χ ∧ (∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) ∧ HasMultiplier₂ (Z.κ e) (χ e)) ∧
  (∀ n (μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsOuterHomologyQuotient D μ → ((∀ᶠ e in 𝓝 1, μ e = 1) → n = 0) ∧ ((∀ᶠ e in 𝓝 1, IsNilpotent (μ e - ((χ e : ℤ_[p]) : ℚ_[p]) • 1)) → ∀ᶠ e in 𝓝 1, μ e = ((χ e : ℤ_[p]) : ℚ_[p]) • 1)) ∧
  ∀ (n : ℕ → ℕ) (μ : ∀ i, Z.E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup Z.E), (∀ i, IsOuterHomologyQuotient D (μ i) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → ∃ (s : Z.E) (φ : ℂ_[p] →+ ℂ_[p]),
    φ (lm p (zC p (χ s))) = 1 ∧ ∀ i, ∀ z ∈ (lm p (bc (μ i s))).charpoly.roots, φ z = 0 ∨ φ z = 1
end
end ProPGrothendieck.SO.S
