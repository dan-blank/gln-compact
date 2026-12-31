import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.ZariskiClosure
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Finset
variable {F P B ι κ : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]

structure Cover (c : P → P) (cB : B → B) (π : P → B) (m : ℕ) : Prop where
  inv : Function.Involutive c
  invB : Function.Involutive cB
  comm : ∀ a, π (c a) = cB (π a)
  lift : ∀ q, ∃ a, π a = q ∧ (cB q = q → c a = a)
  card : ∀ q, Nat.card {a // π a = q} = m

variable {c : P → P} {cB : B → B} {π : P → B} {m r : ℕ} {Lim : Set P → Pair P F → Prop} {G : Pair P F}

def Translates (cB : B → B) (π : P → B) (Lim : Set P → Pair P F → Prop) (G : Pair P F) : Prop :=
  ∀ C : Matrix B B F, IsSkew cB C → Lim .univ fun e => G e + C.submatrix π π

variable [Infinite F] (S : IsLim c Lim) (o : Cover c cB π m) (h2 : (2 : F) ≠ 0) (hG : ∀ e, IsSkew c (G e)) (T : Translates cB π Lim G)
include S o h2 hG T

end ArtinSoluble.G.LayerInduction
