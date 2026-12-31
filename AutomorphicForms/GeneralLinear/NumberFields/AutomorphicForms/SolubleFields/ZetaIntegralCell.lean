import AutomorphicForms.GeneralLinear.ArchimedeanConverse.ConverseData
import AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01
import AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Zeta
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GlobalZetaIntegrand (co_facts continuous_exp_mul_logNormDet H_int H_inv tensor_card norm_le_of_mem_multisetTensor)
open GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition (UnipotentCompactSetOff uni_mul_mem_XS_iff measurableSet_XS ind_congr)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {ι : Type} [Fintype ι]

variable [AdeleTopologyProperties k]

def Cell (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) (ν : Measure (GL (Fin m) ℂ)) (X : Subgroup (G k m)) (x : G k m) (e : ℝ) : Prop :=
  ∀ (F : G k m → ℂ) (B : ℂ) (Ψ : ι → GL (Fin m) ℂ → ℂ), Measurable F → IsInvariantUnipotentTrivialColumns 0 F →
    (∀ h, F h ≠ 0 → ∃ y g, ∃ κ ∈ X, Uni y ∧ h = y * jE g * x * κ) → (∀ g, ∀ κ ∈ X, F (jE g * x * κ) = B * ∏ w, Ψ w (A.gI w g)) →
    (∀ w, Measurable (Ψ w) ∧ INi μ ν (Ψ w)) → ∫ h, F h ∂qm k m 0 = e * B * ∏ w, UnipotentQuotientIntegral₄ μ ν (Ψ w)

end GeneralLinearForms.OneLevel.Zeta
