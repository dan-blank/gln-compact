import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CurveStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ A₂ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {R R₁ : Subgroup (X.Au × X'.Au)} {V : X.ValuationRings} {V' : X'.ValuationRings} {t b : X.Ω} {ρ : Qb p} {e : X.Au → ℤ_[p]} {a : ℂ_[p]}
theorem curveWithCusps_le_trans (a : A.IsCoveringWithSameCusps A₁) (b : A₁.IsCoveringWithSameCusps A₂) : A.IsCoveringWithSameCusps A₂ := ⟨⟨b.1.1.trans a.1.1, b.1.2.1, fun W w c s m r => b.1.2.2 W w (a.2 ▸ c) s (a.1.2.2 W w c s m r) r⟩, b.2.trans a.2⟩
end ProPGrothendieck.CurvesOverTowers
