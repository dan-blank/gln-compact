import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
section
variable {p : ℕ} [Fact p.Prime] {V σ n : Type} [Group V] [TopologicalSpace V] [Fintype n] [DecidableEq n]
def cf (T : (V → ℂ_[p]) → V → ℂ_[p]) (c : V → PS p σ) (v : V) : PS p σ := fun I => T (fun y => c y I) v
def F1 (ρ : V →* Matrix n n (PS p σ)) : Prop := ∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ (ρ q - 1) k l 0 = 0
variable {g : ℕ} (z : Fin g ⊕ Fin g → V)
def IsPolynomialOfDegreeLt (c : ℕ) (f : V → ℂ_[p]) : Prop := Continuous f ∧ ∀ l : List V, l.length = c → IteratedDifference₂ l f = 0
end
def ForAllGroupsWithGenerators (T : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] (g : ℕ), (Fin g ⊕ Fin g → V) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type)
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] (g : ℕ) (a b : Fin g → V), ProP p V → IsProPSurfaceGroup p a b → T p V g (Sum.elim a b)
end ProPGrothendieck.SurfaceGroupOuterActions.M
