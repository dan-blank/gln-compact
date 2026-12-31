import AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.DerivationNormalForm
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Matrix
def AvoidsGeneratorPairInfix {g : ℕ} (i : Fin g) (w : List (Fin g × Bool)) : Prop := ¬ [(i, false), (i, true)] <:+: w
structure WordBasisPresentation (k : Type) [Field k] (g : ℕ) (A : Type) [Ring A] [Algebra k A] where
  x : Fin g × Bool → A
  om : ∑ i, (x (i, true) * x (i, false) - x (i, false) * x (i, true)) = 0
  bs : ∀ i, ∃ B : Module.Basis {w // AvoidsGeneratorPairInfix i w} k A, ∀ w, B w = (w.1.map x).prod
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
def WordBasisPresentation.dg (W : WordBasisPresentation k g A) (n : ℕ) : Submodule k A := Submodule.span k {y | ∃ w : List (Fin g × Bool), w.length = n ∧ y = (w.map W.x).prod}
def WordBasisPresentation.dm (W : WordBasisPresentation k g A) (d n : ℕ) : Submodule k (Matrix (ZMod d) (ZMod d) A) := ⨅ i, ⨅ j, (W.dg n).comap (Matrix.entryLinearMap k A i j)
def Tm.X (t : Tm g d T) {B : Type} [Ring B] (x : Fin g × Bool → B) (a : Fin 4) : Matrix (ZMod d) (ZMod d) B :=
  fun i j => ∑ τ, if t.pl τ = (a, i, j) then x (t.p τ) * (∑ b, t.v τ b • x b) * x (t.q τ) else 0
def FourLetterFamily (k : Type) [Field k] (y : Fin 3 → Fin g × Bool) (j : Fin g × Bool) (u : Fin 4 → k) : Fin g × Bool → k := ∑ i : Fin 3, Pi.single (y i) (u i.castSucc) + Pi.single j (u 3)
def Tm.Gen (t : Tm g d T) (k : Type) [Field k] : Prop :=
  (∀ a i j, j = i + 1 ∨ j = i + 2 → ∃ τ τ', t.pl τ = (a, i, j) ∧ t.pl τ' = (a, i, j) ∧ LinearIndependent k ![fun b => (t.v τ b : k), fun b => (t.v τ' b : k)] ∧
    ∃ b, (t.v τ b : k) ≠ 0 ∧ ∀ σ, t.p σ = t.p τ → t.q σ = t.q τ → (t.v σ b : k) ≠ 0 → σ = τ) ∧
  ∃ y : Fin 3 → Fin g × Bool, Function.Injective y ∧ (∀ i, 2 ≤ (y i).1.val) ∧ ∀ a j, j ∉ Set.range y → ∀ u : Fin 4 → k, IsBasisOrAlternatingTriple u → ∃ τ, (t.pl τ).1 = a ∧ ∀ b, (t.v τ b : k) = FourLetterFamily k y j u b
def Tm.Sym (t : Tm g d T) (sg : ZMod d → ℤˣ) : Prop := ∃ ι : T → T, ∀ τ, ι (ι τ) = τ ∧ t.pl (ι τ) = ((t.pl τ).1, 1 - (t.pl τ).2.2, 1 - (t.pl τ).2.1) ∧
  t.p (ι τ) = t.q τ ∧ t.v (ι τ) = ((sg (t.pl τ).2.1 * sg (t.pl τ).2.2 : ℤˣ) : ℤ) • t.v τ
end
end OuterAction₂
end G
end PadicSections
