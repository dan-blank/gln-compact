import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.DualisingSheafZeros
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CanonicalOperatorStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
def PeriodMatrixExists : Prop := ForAllFiniteGroupHomTuples fun p _ _ Q G _ _ _ _ g h r x => (∃ a b : Fin g → Q, IsProPSurfaceGroup p a b) →
  ∃ ρ₀ : G →* Matrix (Ix h) (Ix h) ℂ_[p], (∀ q, Mx r x (MulAut.conj q) (ρ₀ (r q))) ∧ ∀ (S : NodalCurveWithGroup p Q g) ω ρ F, IsLayerChowData S r ω ρ F → ∃ A F', IsPeriodMatrix₂ S r ω x A ∧ IsNormalisedPullback F A F' ∧ F'.IsHomogeneous (4 * h - 4) ∧
    Function.Surjective A.mulVec ∧ (∀ α, A *ᵥ α = 0 ↔ α ∈ S.CocycleValueSpan r.ker x 1) ∧ ∀ q, A * ρ₀ q = (ρ q).map (algebraMap _ _) * A
def PeriodRigidity : Prop := ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r x => ∀ (S S' : NodalCurveWithGroup p Q g) F F', Dim p (S.CocycleValueSpan r.ker x) → (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, S.CocycleValueSpan r.ker x ζ = S'.CocycleValueSpan r.ker x ζ) → IsPulledBackChowForm S r x F → IsPulledBackChowForm S' r x F' → ∃ c : ℂ_[p], c ≠ 0 ∧ F' = c • F
def IsFrattiniSeries (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (g : ℕ) {G : ℕ → Type} [∀ l, Group (G l)] (r : ∀ l, Q →* G l) {h : ℕ → ℕ} (x : ∀ l, Ix (h l) → Q) : Prop := C.KernelsFormBasis r ∧ ∀ l, IsDeepLayerWithGenerators p g (r l) (x l) ∧
  (∀ κ : MulAut Q, Continuous κ → ∀ q, r l (κ q) = 1 ↔ r l q = 1) ∧ ∀ q : (r l).ker, r (l + 1) q = 1 ↔ ∀ φ : (r l).ker →* Multiplicative (ZMod p), IsLocallyConstant φ → φ q = 1
section
variable (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def FrattiniSeriesExists : Prop := IsOddProPSurfaceGroup p a b → ∃ (G : ℕ → Type) (_ : ∀ l, Group (G l)) (_ : ∀ l, Fintype (G l)) (r : ∀ l, Q →* G l) (h : ℕ → ℕ) (x : ∀ l, Ix (h l) → Q), IsFrattiniSeries p g r x ∧ ∀ l, (r (l + 1)).ker ≤ (r l).ker
def ForAllFrattiniSeries (T : NodalCurveWithGroup p Q g → Prop → Prop → Prop) : Prop := IsOddProPSurfaceGroup p a b → ∀ (G : ℕ → Type) [∀ l, Group (G l)] [∀ l, Fintype (G l)] (r : ∀ l, Q →* G l) (h : ℕ → ℕ) (x : ∀ l, Ix (h l) → Q) (S : NodalCurveWithGroup p Q g) ρ F,
  IsFrattiniSeries p g r x → (∀ l, (r (l + 1)).ker ≤ (r l).ker ∧ ∃ ω, IsLayerChowData (h := h l) S (r l) ω (ρ l) (F l)) → T S (C.AreFormsOfSmoothTower r ρ F g) (HasCyclicFixedElements r ρ F)
end
abbrev io (p : ℕ) [Fact p.Prime] : Qb p →+* ℂ_[p] := algebraMap _ _
def ForAllBaseCharts (T : ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : UnramifiedBaseExtension Z) (G : Type) [Group G] [Fintype G] (h : ℕ), (Y.Q →* G) → (Ix h → Y.Q) → W.X.Ω → AnnulusChart W.X → Prop) : Prop :=
  SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun p _ Y Z W => ∀ [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (G : Type) [Group G] [Fintype G] h (r : Y.Q →* G) (x : Ix h → Y.Q) (t : W.X.Ω) (c : AnnulusChart W.X), IsDeepLayerWithGenerators p Y.g r x → (∀ e q, r (Z.κ e q) = 1 ↔ r q = 1) →
    (∀ V ∈ W.P, Z.HasWeightsZeroOne₂ (W.De V) ∧ Z.HoldsNearOne (W.De V) Z.H2) → (Qb p)⟮t⟯ = (Qb p)⟮c.τ 0⟯ → (∀ V ∈ c.Y0, V ∈ W.P ∧ ∀ s ∈ W.X.PointwiseFixingSubgroup (insert t W.X.ConstantField₃), s • V = V → s ∈ W.X.PointwiseFixingSubgroup W.S) → T p Y Z W G h r x t c
end ProPGrothendieck.SurfaceActionLimitTower.J
