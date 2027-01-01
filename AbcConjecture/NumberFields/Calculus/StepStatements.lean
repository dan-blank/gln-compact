import AbcConjecture.NumberFields.Calculus.Templates
import AbcConjecture.NumberFields.Calculus.GridStatement
import AbcConjecture.NumberFields.Calculus.IndexLocalityStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def Cong (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def newS (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (j : ℕ) : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n) :=
  weightedDegreeLE p _ _ 1 k ⊓ weightedDegreeLE p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ null₀ p _ n k r ⊔ null p _ n k r τ γ U j) * weightedDegreeLE p _ _ 1 k
end

end AbcNumberFields.BlockC
