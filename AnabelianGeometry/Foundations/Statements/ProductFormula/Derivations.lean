import AnabelianGeometry.Foundations.Statements.ProductFormula.Part04
import AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedCharacters
import AnabelianGeometry.Foundations.Statements.ProductFormula.RankOne
import AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def DD : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (V : B.HPlace ka K) t, B.IsUnif V t → ∃ δ : Derivation ka K K, δ t = 1 ∧ (∀ x ∈ V.1, δ x ∈ V.1) ∧
  ∀ (A : Type) [Field A] [Algebra K A] (d : K →+ A), (∀ x y, d (x * y) = x • d y + y • d x) → ∀ x, d x = δ x • d t
def D3 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (H : Subgroup (GK K)) (s : ClosureValuationSubring K) d (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d), IsOpenGaloisSubgroup₂ H → s ≠ ⊤ → IsEllAdicRepUnramifiedOff H Set.univ f →
  ∃ Y Yv, IsInertiaInvariantRoots p H f s Y ∧ IsInertiaInvariantRoots p H (du f) s Yv ∧ Y.card = Yv.card ∧ 0 ∉ Y + Yv
def RankOneImplicationOfDerivations : Prop := DD → RankOneProductFormulaImplication
def CharacterFormulaOfDerivations : Prop := DD → CharacterFormulaImplication
def RamificationOfDerivations : Prop := DD → RamificationImplication
def DualityImplicationReduction : Prop := B2.ChartPointsAndPlaces → D3 → DualityImplication
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
