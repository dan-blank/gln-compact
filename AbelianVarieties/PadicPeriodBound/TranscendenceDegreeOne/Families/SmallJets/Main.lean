import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Sides
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Pw
open MumfordTateTateForms.LU.S (Tiny Shows zi shiftedRename jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open X Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
theorem cut_and_truncatedSeriesPolynomial_and_low : MumfordTateTateForms.LU.S.TruncationSmallJet ∧ MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial ∧ MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty := ⟨MumfordTateTateForms.LU.S.cut, MumfordTateTateForms.LU.S.truncatedSeriesPolynomial_of_moving_presentation MumfordTateTateForms.LU.S.truncatedSeriesMoving_holds MumfordTateTateForms.LU.S.polynomialPresentation_holds, MumfordTateTateForms.LU.S.lowProperty_holds⟩
end TranscendenceDegreeOne.E
