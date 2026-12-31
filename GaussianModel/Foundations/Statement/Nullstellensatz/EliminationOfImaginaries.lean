import GaussianModel.Foundations.Statement.Nullstellensatz.Hensel

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois

variable {V : ℕ → Type} {K L Ω : Lin} [Sited K] [Sited L] [Sited Ω]

abbrev TypeOverField (K : Lin) (V : ℕ → Type) := TermValueList (SumIndex (ElementIndices K) V)

def onPair (D : TypeOverField K (SumIndex V V) → ℝ) (j : SitedFieldEmbedding K Ω) (B B' : Family V Ω) : ℝ := D (typeOver j (B.join B'))

def pairTypes (τ : TypeOverField K V) : Set (TypeOverField K (SumIndex V V)) :=
  {π | ∃ (E : Extension K) (B B' : Family V E.Ω), typeOver E.j B = τ ∧ typeOver E.j B' = τ ∧ typeOver E.j (B.join B') = π}

structure IsCompactInvariant (τ : TypeOverField K V) (D : TypeOverField K (SumIndex V V) → ℝ) : Prop where
  continuous : ContinuousOn D (pairTypes τ)
  self (E : Extension K) {B} : typeOver E.j B = τ → onPair D E.j B B = 0
  symm (E : Extension K) {B B'} : typeOver E.j B = τ → typeOver E.j B' = τ → onPair D E.j B B' = onPair D E.j B' B
  triangle (E : Extension K) {B B' B''} : typeOver E.j B = τ → typeOver E.j B' = τ → typeOver E.j B'' = τ →
    onPair D E.j B B'' ≤ onPair D E.j B B' + onPair D E.j B' B''
  bounded : ∀ ε > 0, ∃ N, ∀ (E : Extension K) (n) (B : Fin n → Family V E.Ω), (∀ a, typeOver E.j (B a) = τ) →
    (Pairwise fun a b => ε < onPair D E.j (B a) (B b)) → n ≤ N

inductive SingletonIndex (m : ℕ) : ℕ → Type
  | mk : SingletonIndex m m

def Family.only {m : ℕ} (X : Ω.Sub (Fin m)) : Family (SingletonIndex m) Ω
  | _, .mk => X

end GaussianFoundations.Nullstellensatz
