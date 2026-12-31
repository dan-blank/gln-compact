import AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.DerivationNormalForm
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Matrix
structure Tm (g d : ℕ) (T : Type) where
  pl : T → Fin 4 × ZMod d × ZMod d
  p : T → Fin g × Bool
  q : T → Fin g × Bool
  v : T → Fin g × Bool → ℤ
  off : ∀ τ, 2 ≤ (p τ).1.val ∧ 2 ≤ (q τ).1.val
  row : ∀ τ τ', (pl τ).2.1 = (pl τ').2.1 → p τ = p τ' → τ = τ'
  col : ∀ τ τ', (pl τ).2.2 = (pl τ').2.2 → q τ = q τ' → τ = τ'
  sup : ∀ τ, (pl τ).2.2 = (pl τ).2.1 + 1 ∨ (pl τ).2.2 = (pl τ).2.1 + 2
section
variable {k : Type} [Field k] {g d : ℕ} {A : Type} [Ring A] [Algebra k A] {T : Type} [Fintype T]
def Tm.X (t : Tm g d T) {B : Type} [Ring B] (x : Fin g × Bool → B) (a : Fin 4) : Matrix (ZMod d) (ZMod d) B :=
  fun i j => ∑ τ, if t.pl τ = (a, i, j) then x (t.p τ) * (∑ b, t.v τ b • x b) * x (t.q τ) else 0
end
end OuterAction₂
end G
end PadicSections
