import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.EigenformOrthogonality
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
def dl {k : ℕ} (a : Fin (k + 1) → ℤ) : ℤ := ∑ i : Fin (k + 1), ((k : ℤ) - 2 * (i : ℕ)) * a i
def LocalMatrixFunctionProperty := Lo.All fun K _ O π Om _ ψ k => ∀ (r : Om) (w : List Om) (s : (Fin (k + 2) → ℤ) → Om) (W : GL (Fin (k + 1)) K → Om) (n : ℕ), r ^ 2 = Nat.card (Lo.κ O) → w.length = k + 2 → 0 ∉ w →
  SymmetricFunctionAlgebra.IsSch (w : Multiset Om) s → Lo.IsLeftWhittakerEquivariant ψ W → Lo.IsRightIntegralInvariant₄ O W →
  ∑ᶠ (a : Fin (k + 1) → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), s (Fin.snoc a 0) * r ^ dl a * W (Lo.pw π a) = OperatorProductCoeff (Lo.Zn O π) (w.map (· / r ^ k)) n W 1
def Mx : Prop := ∀ (K : Type) [Field K] (k : ℕ), (∀ h : GL (Fin (k + 1)) K, IsUp h (up h) ∧ ∀ h', up (h * h') = up h * up h') ∧
  (∀ u : Fin (k + 1) → K, (col u).val = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) ∧ (∀ u', col (u + u') = col u * col u') ∧ ∀ h, up h * col u = col (h.val *ᵥ u) * up h) ∧
  (∀ a b, (cy (k + 2) K).val a b = if a = finRotate _ b then 1 else 0) ∧
  ∀ n : GL (Fin (k + 1)) K, Lo.Up n → Lo.Up (up n) ∧ Lo.sd (up n) = Lo.sd n ∧ Lo.Up (cy (k + 2) K * up n * (cy (k + 2) K)⁻¹) ∧ Lo.sd (cy (k + 2) K * up n * (cy (k + 2) K)⁻¹) = Lo.sd n
end PadicSections.G.FunctionFieldLanglands.Cv
