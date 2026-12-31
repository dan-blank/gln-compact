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

def IndexFitsDatum (x : Idx ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eC k / k ≤ mainTowerWeight x l ∧ (mainTowerWeight x l : ℝ) ≤ τ l + eC k / k + 3 / szC k) ∧
  (∀ i : Fin s, γ i + 2 * eC k ≤ stageCutParameter x i)

open Classical in
def Gap (x : Idx ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, cutLetterExponent k s (i + 1) (stageCutParameter x i) + cC k s (i + 1) * eC k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) ≤ cC k s (i + 1) * (k : ℝ) ^ 2 / 3)

def Cong (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def newS (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (j : ℕ) : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n) :=
  weightedDegreeLE p _ _ 1 k ⊓ weightedDegreeLE p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ null₀ p _ n k r ⊔ null p _ n k r τ γ U j) * weightedDegreeLE p _ _ 1 k
end

def CountExceedsError : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  rB k s s / szC k < (thC k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < thC k s ∧ 2 ≤ thC k s * szC k ∧
  nuC k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → gB d n k s < szC k ∧
    (k + 1 : ℝ) * Real.log ((gB d n k s + 2) * (k + 1)) + 2 ≤ eC k / k * szC k ∧
    (k + 2) ^ (2 * k + 2) * ((gB d n k s + 2) ^ k + 8) ≤ szC k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ szC k ∧
  (k : ℝ) * Real.log (szC k) + k * Real.log (k + 1) + 2 ≤ szC k / (12 * (k : ℝ) ^ 3)

end AbcNumberFields.BlockC
