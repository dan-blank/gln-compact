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

end AbcNumberFields.BinaryForm
