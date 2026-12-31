import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cells

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
variable {Ω Γ Γ' Ω' : Type} [Fintype Ω] [Fintype Γ] [Fintype Γ'] [Fintype Ω'] {ε ε' : ℝ}

omit [Fintype Ω] in
theorem det_top (f : Ω → Γ) : Det (card Γ) ⊤ (Setoid.ker f) :=
  det_ker_iff.2 fun _ => ⟨Finset.univ, le_rfl, fun _ _ => Finset.mem_univ _⟩
def OptionValueType (Γ Γ' : Type) {ι : Type} : Option ι → Type
  | none => Γ
  | some _ => Γ'
instance {ι : Type} : ∀ k : Option ι, Fintype (OptionValueType Γ Γ' k)
  | none => ‹Fintype Γ›
  | some _ => ‹Fintype Γ'›

end At
end HeightLimitLattices
