import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.InvariantSurjection
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.VanishingOrder
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A₀ : Cu X P) (A : Cu X Q)
def Cu.HasIsolatedRows {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (l : Q → ℂ_[p]) (V : Fin r → A.P) (T : Set (Fin r)) (R : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (f : Fin r → ℂ_[p]⟦X⟧) : Prop := (∀ j, f j ∈ ExponentialSumRing (Set.range l) ∧ f j ≠ 0) ∧ (∀ j k, R j k ∈ ExponentialSumRing (Set.range l)) ∧ R.det ≠ 0 ∧
  HoldsNearIdentity₃ X fun s => ∀ κ (g : Fin r → X.Au) (o : CharacterSpace₂ p (⊤ : Subgroup Q)) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), A.IsCompatibleAutomorphismPair s κ → (∀ j, g j ∈ A.J ∧ s • (V j).1 = g j • (V j).1) → o.1 = 1 →
    (∀ j k, IsGermAt l o (fun ψ => my ⊤ x i e κ ψ.1 j k) (M j k)) → ∀ j, ∃ (c : ℂ_[p]⟦X⟧) (a : Fin r → ℂ_[p]⟦X⟧), c ≠ 0 ∧ (∀ n, j ∈ T ∨ n ∈ T → a n = 0) ∧ ∀ k,
      c * (zC p (X.χ s) • ex (l (A.π (g j))) * ga (X.res s) (f j) * (R * M) j k - f j * (ex (l (x i)) - 1) ^ 2 * ga (X.res s) (R j k)) = ∑ n with n < j, a n * ga (X.res s) (R n k)
end
def BigGroupZariskiDense : Prop := ForAllMatrixRepresentations fun p _ r _ _ _ ρ => HasMaximalConjugationSpan (Set.range ρ) → ∀ (f : MvPolynomial (Fin r × Fin r) ℂ_[p]) n, f.IsHomogeneous n → (∀ g, MvPolynomial.eval (fun k => ρ g k.1 k.2) f = 0) → f = 0
end ProPGrothendieck.HyperbolicCurves
