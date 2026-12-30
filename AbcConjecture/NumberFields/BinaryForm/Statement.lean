module
public import AbcConjecture.NumberFields.BinaryForm.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality

def affinePart {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def RootsAt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (JetTheory.Kb p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (formEval G 0 1) →
    ∀ (Δ₀ : WittVector p (JetTheory.Kb p)) (u w : Polynomial (WittVector p (JetTheory.Kb p))), IsUnit Δ₀ →
      u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀ →
      ∃ θ : Fin q → WittVector p (JetTheory.Kb p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (formEval G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure FormData (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : Letter r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (relation (𝓞 F) r K' G s₀ n₀ M i) = 0
  homog : G.IsHomogeneous q
  coeff : ∀ i, lh (G.coeff i) ≤ o
  disc : ∃ (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = formEval G 0 1 * Δ₀ ∧
    u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z Letter.numer ≠ 0
  const : r * lp s₀ ≤ o ∧ lp n₀ ≤ o ∧ lp M ≤ o ∧ lh Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : lh (z Letter.numer) ≤ h + o ∧ lh (z Letter.denom) ≤ h + o
  norm_a : d * (h - o) ≤ lp (Algebra.norm ℤ (z Letter.numer))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : lh (z Letter.beta) ≤ (q * h - A + o) / r
  core : lh (z Letter.core) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ lp (Algebra.norm ℤ (z Letter.lead))
  all : ∀ x, lh (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

end AbcNumberFields.BinaryForm
