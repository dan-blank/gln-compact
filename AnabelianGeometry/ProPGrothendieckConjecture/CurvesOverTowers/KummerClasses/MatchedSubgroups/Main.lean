import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.SheetsWithZeros
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.LogDeterminant

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {n : ℕ} {R : Subgroup (X.Au × X'.Au)}
abbrev swapProdSubgroup (R : Subgroup (X.Au × X'.Au)) : Subgroup (X'.Au × X.Au) := R.map MulEquiv.prodComm.toMonoidHom
def IsTwoSidedCorrespondence (A : CurveWithCusps X) (A' : CurveWithCusps X') (n : ℕ) (R : Subgroup (X.Au × X'.Au)) : Prop := A.IsHalfIsomorphismGraph A' n R ∧ A'.IsHalfIsomorphismGraph A n (swapProdSubgroup R)
def IsMatchedSubgroupPair (R : Subgroup (X.Au × X'.Au)) (H : Subgroup X.Au) (H' : Subgroup X'.Au) : Prop := ∀ s s', (s, s') ∈ R → (s ∈ H ↔ s' ∈ H')
variable (b : IsTwoSidedCorrespondence A A' n R)
include b
variable (lv : LevelsRanksParameters) (p2 : p ≠ 2)
include lv p2
variable (l : A.IsCoveringWithSameCusps A₁) (l' : A'.IsCoveringWithSameCusps A₁') (c : IsMatchedSubgroupPair R A₁.J A₁'.J)
include l l' c
end ProPGrothendieck.CurvesOverTowers
