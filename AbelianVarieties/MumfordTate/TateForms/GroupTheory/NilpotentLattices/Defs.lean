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

open Classical in
def At {G : Type} [Group G] [Fintype G] (θ : Matrix G G ℂ) (k : G) (B : Set G) (ν ε₁ ε₂ : ℝ) : Prop :=
  ∃ t t' b : Matrix G G ℂ, (b.rank : ℝ) ≤ ν * Fintype.card G ∧ (∀ v, b *ᵥ v = 0 → t *ᵥ v = θ *ᵥ v) ∧
    (∀ x y, ‖t x y - if x * k = y then 1 else 0‖ ≤ ε₁) ∧ (∀ x y, ‖t x y - t' x y‖ ≤ ε₂) ∧
    ∀ x y, t' x y ≠ 0 → x⁻¹ * y ∈ B

end MumfordTateTateForms.V
