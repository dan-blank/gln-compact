import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cells

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
variable {Ω Γ Γ' Ω' : Type} [Fintype Ω] [Fintype Γ] [Fintype Γ'] [Fintype Ω'] {ε ε' : ℝ}

def OptionValueType (Γ Γ' : Type) {ι : Type} : Option ι → Type
  | none => Γ
  | some _ => Γ'
instance {ι : Type} : ∀ k : Option ι, Fintype (OptionValueType Γ Γ' k)
  | none => ‹Fintype Γ›
  | some _ => ‹Fintype Γ'›

end At
end HeightLimitLattices
