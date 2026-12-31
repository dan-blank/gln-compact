import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.FunctionReductions

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {κ : ArtinSchreierExponent₂ p} {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {a b : Qb p} {W : X.ValuationRings} {s : X.Au} {w : X.Ω} {x : ArtinSchreierPoint₂ κ}
variable {H : Subgroup X.Au} (h : VertexSubgroupDataOfExponent κ A U v χ r H)
include h
namespace VertexSubgroupDataOfExponent
def M (w : X.Ω) (F : ArtinSchreierPoint₂ κ →₀ ℤ) : Prop := ∃ c g, (X.c c * w, g) ∈ h.T ∧ g ≠ 0 ∧ 0 ≤ F ∧ mE F = Ideal.span {g}
end VertexSubgroupDataOfExponent
omit h
end ProPGrothendieck.CurvesOverTowers.N
