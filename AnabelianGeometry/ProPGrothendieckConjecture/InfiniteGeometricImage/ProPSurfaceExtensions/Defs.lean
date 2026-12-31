import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V MulAction Multiplicative
open ProPGrothendieck.SO.U (IsPairingDual)
def H2 (p : ℕ) (F : Type) [Group F] [TopologicalSpace F] : Prop := ∀ c : F → F → ZMod p, Z2 1 c → ∃ u, IsCoboundaryOn ⊤ 1 c u
def ForallProfiniteGroups (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] [FirstCountableTopology B], AbsoluteGrothendieck.SecondMomentDistributions.ProP p B → T p B
def InfiniteIndexClosedSubgroups : Prop := ForallSurfaceGroups fun p _ Y => FirstCountableTopology Y.Q ∧ ∀ N : Subgroup Y.Q, IsClosed (N : Set Y.Q) → ¬ IsOpen (N : Set Y.Q) → H2 p N
def ForallFaithfulOnSurfaceGroup (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B], Prop) : Prop := ForallProfiniteGroups fun p _ B _ _ => ∀ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (j : Y.Q →* B), Continuous j → Function.Injective j → IsOpen (j.range : Set B) → j.range.Normal →
  Subgroup.centralizer (j.range : Set B) = ⊥ → T p B
def MaximalFiniteSubgroups : Prop := ForallFaithfulOnSurfaceGroup fun p _ B _ _ => ∀ α : B →* Multiplicative ℤ_[p], Continuous α → α ≠ 1 → ∃ (n : ℕ) (M : Fin n → Subgroup B), (∀ i, Finite (M i)) ∧ ∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃! s : Σ i, B ⧸ M i, A ≤ stabilizer B s.2
end ProPGrothendieck.SO.D
