import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Multiplicative PowerSeries Matrix ProPGrothendieck.SO.F ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime]
def rt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ_[p]) : Multiset ℂ_[p] := (lm p (bc M)).charpoly.roots
def T1 (φ : ℂ_[p] →+ ℝ) (z : ℂ_[p]) : Prop := z ≠ 0 ∧ (φ z = 0 ∨ φ z = 1)
variable (p) in
def PositiveAndGeneralWeights {E : Type} [Group E] [TopologicalSpace E] (M : ∀ n, (E →* Matrix (Fin n) (Fin n) ℚ_[p]) → Prop) : Prop := (∃ (s : E) (φ : ℂ_[p] →+ ℝ), ∀ n μ, M n μ → ∀ z ∈ rt (μ s), 1 ≤ φ z) ∧
  ∀ (n : ℕ → ℕ) (μ : ∀ i, E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup E) (u : E →* ℤ_[p]ˣ) e, (∀ i, M _ (μ i) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → n 0 ≠ 0 → Continuous u → ¬ IsOfFinOrder (u e) →
    ∃ (s : E) (φ : _), ¬ IsOfFinOrder (u s) ∧ (∀ i, ∀ z ∈ rt (μ i s), T1 φ z) ∧ ∃ z ∈ rt (μ 0 s), φ z = 1
variable {Y : ClosedProPSurfaceGroup p}
def IsClosedNormalCharacterKernelData {Z : SurfaceActionWeightCriterion.Ac Y} (D : Subgroup Z.E) (u : Z.E →* ℤ_[p]ˣ) : Prop := IsClosed (D : Set Z.E) ∧ D.Normal ∧ Z.j.range ≤ D ∧ D ≤ u.ker ∧ Continuous u ∧ (∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) ∧ HasMultiplier₂ (Z.κ e) (u e)) ∧ PositiveAndGeneralWeights p fun _ => S.IsOuterHomologyQuotient D
variable (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q)
end
end ProPGrothendieck.SO.A.U
