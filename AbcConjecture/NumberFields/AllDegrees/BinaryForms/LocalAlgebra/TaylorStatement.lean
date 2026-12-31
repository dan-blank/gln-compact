import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.Defs

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (frameOrd)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (lowSum twist levelWeight)

def HighPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : O K (constDepth 2 (m + 1))) (x : Pt p (Fin 2) (O K (depOne r m)))
    (w : WittVector p (O K (depOne r m))) (D' Λ Γ : ℝ),
    P ∈ weightedDegreeLE p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w]) P -
        lowSum p K m P x ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] ∈
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 ((Λ + Γ) * D')

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
