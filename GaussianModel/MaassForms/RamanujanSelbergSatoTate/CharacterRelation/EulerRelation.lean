import GaussianModel.MaassForms.RamanujanSelbergSatoTate.Statement
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Order
import GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Character
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace Maass.Further.Relation
open Filter Topology Complex Finset Statement

variable {N m p : ℕ} {a : ℕ → ℂ} {z w s : ℂ}

theorem analyticAt_cpow (h : p.Prime) (s : ℂ) : AnalyticAt ℂ (fun s => (p : ℂ) ^ (-s)) s :=
  (differentiable_neg.const_cpow (.inl (mod_cast h.ne_zero))).analyticAt s

variable (r : ∀ p : Unramified N, ‖satake (a p)‖ = 1)
include r

end Maass.Further.Relation
