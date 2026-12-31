import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SingleMatrix
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.OperatorAlgebra

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S.Kv
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PP ValLat HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem UltrafilterModuleSystem
set_option backward.isDefEq.respectTransparency false

variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {ι κ μ ν ν' ι' κ' : ExponentialSizeIndexSets b} {S : UltrafilterModuleSystem b R G} {x : S.X ι} {y : S.X κ}
  {𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))} {t : Mat R κ ι}
abbrev IndexMapCondition (ι κ : ExponentialSizeIndexSets b) (f : ∀ j, ι.ι j → κ.ι j) : Prop := (∀ᶠ j in (b.U : Filter ℕ), Function.Injective (f j)) ∧ ι.Sim κ
theorem le_one (x : S.X ι) : S.MatrixCarriesInto (fun _ => 1) x x := (congrArg _ (op_one' x)).mp (MatrixCarriesInto.op .one x)
theorem all' {𝒜 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (R j))} {θ : Mat R ι ι} (q : S.AsymptoticMatrixCondition θ)
    (h : ∀ T : ∀ j, Submodule.span (R j) (𝒜 j), S.MatrixCarriesInto (fun j => (T j).1) x (S.op θ x)) : S.Into (RenamingMatrixPairSets.of 𝒜) x (S.op θ x) :=
  (UltrafilterModuleSystem.all _ (fun _ => ⊥) q (fun _ _ e => by simp [Subgroup.mem_bot.1 e]) (fun γ => by simp only [Subgroup.mem_bot.1 (γ _).2]; exact op_one' x) h).span
    (.of_forall fun _ t a => Submodule.subset_span ⟨t, Submodule.subset_span a, 1, one_mem _, (Matrix.mul_one _).symm⟩)
variable {f : ∀ j, ι.ι j × ν.ι j → ι'.ι j} {f' : ∀ j, κ.ι j × ν'.ι j → κ'.ι j} {Θ : Mat R κ' ι'}
variable (p : IndexMapCondition (ι.mul ν) ι' f) (p' : IndexMapCondition (κ.mul ν') κ' f')
include p p'
end JetModuleSystems.S.Kv
