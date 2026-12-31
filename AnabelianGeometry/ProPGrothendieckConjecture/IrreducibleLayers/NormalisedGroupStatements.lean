import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation IsNilpotentPart IsInducedOperator IsInertiaSectionWithSenOperators PowerTraceConditionOutside HasIntegralEigenvalues₂ IsMultiplicationOnMetabelianJets IsPolynomialInHomsOn ActionLogarithm)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroup IsDifferenceNilpotentLayer)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (G : Subgroup X.E)
abbrev ka : Set (X.Q → X.Q) := (X.κ ·) '' (G : Set X.E)
def IsRigidFamily (Θ : Fam p X.E) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ Φ, SurfaceGroupOuterActions.IsOuterRepresentation ρ → SurfaceGroupOuterActions.IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) (Θ ι ρ) Φ → ∀ e ∈ G,
  Φ.eval (fun x => (bc (ρ e) * Θ ι ρ * bc (ρ e⁻¹)) x.1 x.2) = Φ.eval fun x => Θ ι ρ x.1 x.2
def LogKillsPowerClasses (y : X.Q) (e : X.E) : Prop := ∀ O (k : ℕ) (f : X.F), IsOpenActionStableSubgroup O → IsZeroExtendedHom O f → ActionLogarithm e f (y ^ p ^ k) = 0
end
def A0 (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), Subgroup X.E → Prop) : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ G : Subgroup X.E, IsClosed (G : Set X.E) → X.j.range ≤ G → G ≤ X.χ.ker → T p X G
def J2 : Prop := A0 fun p _ X G => ∀ Θ (T : X.F → X.F) (O : Subgroup X.Q) y l (z : ℂ_[p]), IsNaturalTensorDerivation X.χ 1 Θ → IsRigidFamily G Θ → IsInducedOperator Θ T → IsOpenCharacteristicSubgroup O → IsZeroExtendedHom O l → T l = z • l → (∀ k : ℤ, z ≠ k) → IsTraceRatioConstantAlong p (ka G) O (IsFiniteOrderCharNontrivialAt p y) l
def AbelianTowerOverLayer : Prop := SurfaceGroupOuterActions.ForAllFrattiniTrivialActions fun p _ X => ∀ O : Subgroup X.Q, IsOpenCharacteristicSubgroup O → ∃ c, ∀ n, ∃ N, (∀ y, y ∈ N ↔ y ∈ O ∧ ∀ f : X.Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ IsOpenCharacteristicSubgroup N ∧ IsDifferenceNilpotentLayer N (c * p ^ n) ∧
  N.relIndex O = p ^ (n * (O.index * (2 * X.g - 2) + 2))
def UniversalFrameExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), ∃ (X : Fr p) (φ : X.Q ≃ₜ* Y.Q) (N : OpenSubgroup Y.Q), Function.Injective X.κ ∧ ∀ (k : MulAut Y.Q) (u : ℤ_[p]ˣ), Continuous k → (∀ q, (k q)⁻¹ * q ∈ N) ∨ k ∈ MulAut.conj.range →
  NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) k u → ∃ e, X.χ e = u ∧ ∀ q, φ (X.κ e q) = k (φ q)
end ProPGrothendieck.IR
