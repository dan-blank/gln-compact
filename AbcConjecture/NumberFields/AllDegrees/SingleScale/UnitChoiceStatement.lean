import AbcConjecture.NumberFields.AllDegrees.SingleScale.SlopeLawStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights NumberField
open AbcNumberFields.E (Lev Num Big mW ExponentBound₂)

variable {A : Host} {n : ℕ}
structure Over (S₀ : Lev A.d₀ n) (S : Window A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDisc A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.lP = S₀.lP ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.Rm = S₀.Rm ∧ S.Dm = S₀.Dm ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def WindowExists : Prop := ∀ {A : Host} {n : ℕ} (S₀ : Lev A.d₀ n) (ξ : ∀ P : Nat.Primes, CombOver (p := P) (A.A₀.res P) n),
  Laws A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, Continued (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : Window A n, Over S₀ S
end AbcNumberFields.DegreeFree.Layer
