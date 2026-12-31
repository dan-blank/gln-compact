import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.ZariskiClosure
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
import ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F F' R P B Z Δ σ : Type} [Field F] [Field F'] [CommRing R] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]

structure Normal (π : P → B) (m : R) (g : Matrix (B ⊕ Z) (B ⊕ Z) R) (G : Matrix (P ⊕ Z) (P ⊕ Z) R) : Prop where
  inrInrEq : ∀ z y, G (inr z) (inr y) = m * g (inr z) (inr y)
  wz : ∀ w z, G (inl w) (inr z) = g (inl (π w)) (inr z)
  zw : ∀ w z, G (inr z) (inl w) = g (inr z) (inl (π w))

variable {g : Matrix (B ⊕ Z) (B ⊕ Z) F} {π : P → B} {m : F}

theorem circ_sum (M : Δ → Δ → R) (inv : ∀ h k l, M (h * k) (h * l) = M k l) (k k' : Δ) : ∑ l, M l k = ∑ l, M k' l :=
  Fintype.sum_equiv (Equiv.divLeft (k' * k)) _ _ fun l => by rw [← inv (k' / l)]; simp [div_mul_eq_mul_div]

structure Above (g : Matrix B B R) (G : Matrix (B × Δ) (B × Δ) R) : Prop where
  inv : ∀ q q' h k l, G (q, h * k) (q', h * l) = G (q, k) (q', l)
  push : ∀ q q' k, ∑ l, G (q, k) (q', l) = g q q'

def Varies (cB : B → B) (G : Matrix (B × Δ) (B × Δ) F) : Prop :=
  ∀ q q', q' ≠ q → q' ≠ cB q → ∀ x, (¬ ∀ k l, G (q, k) (q', l) = x) ∧ ¬ ∀ k l, G (q', l) (q, k) = x

end ArtinSoluble.G.LayerInduction
