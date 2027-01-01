import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists
import AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums
import AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
def GgU (A : G k (m + 1) → G k m → ℂ) : Prop := ∃ r : ℝ, ∀ (C' C : ℝ) (N : ℕ), ∃ (M : (Ad k)ˣ) (B : ℝ), ∀ o' ∈ BoundedEntriesSet₂ C', ∀ y t o, Uni y →
  o ∈ BoundedEntriesSet₂ C → ‖A o' (y * dg t * o)‖ ≤ B * ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i))
def nm {n : ℕ} (y : GL (Fin n) (EE k)) : ℝ := ‖y.val‖ + ‖y.inv‖
end

def CongruenceSubgroupWeakApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ), IsClopen {g : G k n | Cong T M g} ∧ Cong T M (1 : G k n) ∧
  ∀ g : G k n, (∃ γ, Cong T M (rat γ * g)) ∧ (Cong T M g → Cong T M g⁻¹ ∧ ∀ h, Cong T M h → Cong T M (g * h))
end GeneralLinearForms.ConverseTheoremPreliminaries
