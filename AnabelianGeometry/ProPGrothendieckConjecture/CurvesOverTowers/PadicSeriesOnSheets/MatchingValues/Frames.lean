import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CompatiblePairs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} (W : CurveWithCusps X → CurveWithCusps X' → ℕ → Subgroup (X.Au × X'.Au) → Prop) {A D E : CurveWithCusps X} {A' D' E' : CurveWithCusps X'} {R S : Subgroup (X.Au × X'.Au)}
def frameProperties : Prop := ∀ A A' n R, W A A' n R → A.IsHalfIsomorphismGraph A' n R ∧ A'.IsHalfIsomorphismGraph A n (R.map MulEquiv.prodComm.toMonoidHom) ∧ IsClosed (R.map (X.res.prodMap X'.res) : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) ∧ (∃ g ∈ R, X.res g.1 ≠ 1) ∧
  (∀ r c, A.RankCuspCondition r c → A'.RankCuspCondition r c) ∧ (∀ e, A.IsPadicClass p e → ∃ e', A'.IsPadicClass p e' ∧ MatchAlongGraph A R e e') ∧ (∀ e', A'.IsPadicClass p e' → ∃ e, A.IsPadicClass p e ∧ MatchAlongGraph A R e e') ∧
  (∀ A₁, A.IsCoveringWithSameCusps A₁ → ∃ A₁' R₁, A'.IsCoveringWithSameCusps A₁' ∧ W A₁ A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧ ∀ A₁', A'.IsCoveringWithSameCusps A₁' → A.IsCoveringGroup ((R ⊓ A₁'.J.comap (MonoidHom.snd X.Au X'.Au)).map (MonoidHom.fst _ _))
variable {W} (p2 : p ≠ 2)
include p2
variable (H : frameProperties W) (w : W A A' n R)
include H w
variable (ly : ValuesAtPointsOverPoint₂) (lf : LF)
include ly lf
end ProPGrothendieck.CurvesOverTowers
