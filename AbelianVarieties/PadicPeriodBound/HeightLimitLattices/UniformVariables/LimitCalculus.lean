import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.ShiftedSumNorm

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section
variable {𝕀 : Type} {𝓕 : Filter 𝕀} {W : 𝕀 → Type} [∀ i, Fintype (W i)] {Lg : 𝕀 → ℝ}
variable {Γ Γ' : 𝕀 → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Γ' i)] {c c' : ℝ}
def optionFinValueType (J : ℕ) (A B : Type) : Option (Fin J) → Type
  | none => A
  | some _ => B
instance (J : ℕ) (A B : Type) [a : Fintype A] [b : Fintype B] : ∀ o, Fintype (optionFinValueType J A B o)
  | none => a
  | some _ => b
end

namespace Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd)
theorem M_pos (j k) : 0 < S.M j k := Nat.pos_of_dvd_of_pos (S.M_ge j k).2 (NeZero.pos _)
instance (j) : Nonempty (S.Ω j) := ⟨(0, fun c => ⟨0, S.M_pos j c.1⟩)⟩
instance (i) : Nonempty (S.RowsResiduesBoxes i) := ⟨(0, Classical.arbitrary _)⟩
variable {S}
end Setup

end HeightLimitLattices
