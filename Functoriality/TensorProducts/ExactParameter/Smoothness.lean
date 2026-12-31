import Functoriality.TensorProducts.ExactParameter.Defs
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.LieDerivative
import Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
open NumberField Filter Topology Set NormedSpace
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.Sm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ rI lc)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isOpen_range_rI isEmbedding_rI)
open RankinSelbergTheory.S1 (eX rI_eX_eq_exp_smul eX_zero lc_mul)
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (GK)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def eG (Y : ArchimedeanMatrixAlgebra₂ K n) (t : ℝ) : GK K n := (eX Y t, 1)
def HasRightDeriv (φ : Fa K n) (Y : ArchimedeanMatrixAlgebra₂ K n) (ψ : Fa K n) : Prop := ∀ g, HasDerivAt (fun t => φ (g * eG Y t)) (ψ g) 0
end Sm
end FontaineMazurTheory
