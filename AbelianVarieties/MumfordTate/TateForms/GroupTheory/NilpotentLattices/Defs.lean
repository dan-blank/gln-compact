import AbelianVarieties.MumfordTate.TateForms.FundamentalGroups.PointedCurves.Statement
import AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Matrix
open scoped Pointwise

noncomputable section
namespace MumfordTateTateForms.V

structure NilLat (G : Type) [Group G] (s : ℕ) where
  lam : G →* Matrix (Fin s) (Fin s) ℤ
  tri : ∀ γ a b, a ≤ b → lam γ a b = if a = b then 1 else 0
  o : Fin s → ℤ
  cyc : Submodule.span ℤ (Set.range fun γ => lam γ *ᵥ o) = ⊤
  S : Set G
  S_fin : S.Finite
  S_one : 1 ∈ S
  S_inv : ∀ γ ∈ S, γ⁻¹ ∈ S
  S_gen : Subgroup.closure S = ⊤

variable {G : Type} [Group G] {s : ℕ} {K : IntermediateField ℚ ℂ}

variable {X : NilLat G s}

end MumfordTateTateForms.V
