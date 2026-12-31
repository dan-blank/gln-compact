import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Statement
import AbelianVarieties.MumfordTate.TateForms.Parts.Part08

open Matrix Fintype MvPolynomial Complex
noncomputable section
namespace JetModuleSystems.G
open AbcFoundations HeightLimitLattices FiniteLengthSystem MumfordTateTateForms.AE

variable {ι κ : Type} [Fintype ι] [Fintype κ]
def Lam (Q : Form ι) (k : ℝ) : Prop := ∀ x : ι → ℤ, x ≠ 0 → Real.exp (2 * k) ≤ Q fun i => x i
def LowStmt : Prop := ∀ {A : Arith} (dg : Degree A), ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (Q : Form ι) (k : ℝ),
  A.Word S → Q.PosDef → Lam Q k → k * lg S - C * mu (card ι) ≤ HeightForForm dg S Q
end JetModuleSystems.G
