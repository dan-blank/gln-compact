import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
def IsClassWithoutForm {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (A : CurveWithCusps X) (e : X.Au → ℤ_[p]) : Prop := A.IsPadicClass p e ∧ ∀ t V ρ b c φ, A.Lo t V ρ b e c φ → c = 0 ∧ φ = 0
def NearbyFibres : Prop := ForallCurvesWithCusps fun p _ X A => ∀ f c (t b : X.ValuationRings → X.Ω) (ρ : X.ValuationRings → Qb p), Transcendental (Qb p) f → A.J ≤ X.PointwiseFixingSubgroup {f} → (∀ V ∈ X.PP f {c}, A.IsDiscSheet₂ (t V) V (ρ V) (b V)) →
  ∃ F ⊆ X.PP f {c}, F.Finite ∧ ∀ᶠ z in 𝓝 c, ∀ W ∈ X.PP f {z}, ∃ V ∈ F, ∃ s ∈ A.J, s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (t V) V (ρ V) (b V)
end ProPGrothendieck.CurvesOverTowers
