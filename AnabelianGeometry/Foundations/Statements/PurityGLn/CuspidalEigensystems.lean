import AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
def Isb (sq : LadicAlgebraicClosure₂ l) (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)) : Prop := ∃ (s : ℕ) (d : Fin s → ℕ) (C : Fin s → Sat ka K (LadicAlgebraicClosure₂ l)), (∀ i, Cusp (d i) sq S (C i)) ∧ ∀ V : P ka K, V.1 ∉ S → A V = ∑ i, C i V
def Pos (z : GK K) : Prop := ∃ p n : ℕ, p.Prime ∧ (p : K) = 0 ∧ 1 ≤ n ∧ ∀ x : Cl K, IsOfFinOrder x → z x = x ^ p ^ n
def Z1 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ _ => ∀ (N : ℕ) (d : Fin N → ℕ) (σ : (i : Fin N) → Gal K l (d i)), (∀ i, (σ i).IsIrreducibleFiniteOrderDet ka) → ∃ z, Pos z ∧ ∀ i, (σ i).ρ z = 1
def Z2 := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ sq r => ∀ (S : ValuationSubringSet K) (A : Sat ka K (LadicAlgebraicClosure₂ l)) (σ : Gal K l r) z, S.Finite → Pos z → (∀ x ∈ (σ.ρ z).val.charpoly.roots, IsOfFinOrder x) →
  (∀ V : P ka K, V.1 ∉ S → σ.HasFrobeniusRootsAt V (A V)) → Isb sq S A
end PadicSections.G.PurityGeneralLinear
