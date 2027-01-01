import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def shR (a : Multiset (ℤ × ℂ)) (y : ℝ) : Multiset (ℤ × ℂ) := a.map fun z => (z.1, z.2 - y)
section
variable {k : Type} [Field k] [NumberField k]
def Sim (v w : Pl k) : Prop := v.asIdeal.under ℤ = w.asIdeal.under ℤ
end

def St_sim : Prop := ∀ (k : Type) [Field k] [NumberField k], (∃ l f : Pl k → ℕ, ∀ v, (l v).Prime ∧ 0 < f v ∧ q v = (l v : ℝ) ^ f v ∧ ∀ w, Sim v w ↔ l v = l w) ∧
  (∀ v : Pl k, {w | Sim v w}.Finite) ∧ Infinite (Pl k)

end GeneralLinearForms.ConverseTheoremPreliminaries
